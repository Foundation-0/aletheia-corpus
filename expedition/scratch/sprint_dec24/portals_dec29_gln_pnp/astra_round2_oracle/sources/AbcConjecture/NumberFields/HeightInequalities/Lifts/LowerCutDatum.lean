import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.NumberFields.Effective.PolynomialLifts.CurveTruncation
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.IntegerNodes
import AbcConjecture.Foundations.JetTheory.LiftByCutting.Bands

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace CutDatumLower

theorem le_mul_psi {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ) (hμ : μ ∈ win η' l) :
    l ≤ ρ * (psi η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (hi η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, hi] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [psi, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense]

theorem nrm_le {m n : ℕ} {x : UniformVariablePoint W m} (hx : IsNormalPoint x) (hle : ShiftLe x (FZ W)) {E : NameSampleSpace → ZMod (p ^ m)} (hE : Unif E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : nrm (x E) ≤ t := by
  refine (nrm_le_of_le hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end CutDatumLower
open CutDatumLower

theorem cutDatumLower : CutDatumLower := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη hη' hρ he hj
  have hp := hN.seven
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((win η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul hη' hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ win η' l <;> simp [windowIndicator, hμ]
  obtain ⟨q, hq, hcut⟩ := cut_on_set (S := win η' l) O hη' hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((win η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at hcut
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.ent.2.1]
  have mono : ShiftLe (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono hη' hG (hq.smul hη' hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.η0
      have hi₀ : 0 ≤ hi η l := by rw [hi]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, WindowUpperEndNNReal, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ hi η l := by rw [hi]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ win η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact le_mul_psi l.2 hρ' he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.read_up hη' j.le_succ
  have hl := O.lift_smul_G hη' hG l
  have hy := O.lift_smul_G hη' hG (hiN η l)
  refine ⟨q, ⟨⟨hG'.isNormalPoint₂, hG.isNormalPoint₂, hq.isNormalPoint₂⟩, ⟨by simpa using hG'.le, hG.le_F hη', hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, uA₂, -⟩ := unif_pair_iff.1 hA
  have shift : WindowTowerLifts.PShift (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift hη' hG le_rfl hL
  have shiftq : WindowTowerLifts.PShift q (fun E => hiN η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift hη' hG le_rfl hL
  have label : ∀ v, lab (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (WindowTowerLifts.node p (n3 v)) = l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.label_node hA _
  have six : WindowTowerLifts.node p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [WindowTowerLifts.node]
  have hu := WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber label 6
  have ext := (WindowTowerLifts.node_injective (WindowTowerLifts.threeNodes_injective_zmod hp)).extend_apply c fun _ => 0
  have add : hZ p (fun v => (n3 v : ℤ))
      (fun v => (l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      hZ p (fun v => (n3 v : ℤ)) (fun v => l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        hZ p (fun v => (n3 v : ℤ)) c 6 := by
    rw [WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v), WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber ext]
    refine (hx.curve_box_indep hη' hG hA _ hi _ (fun v hv => ?_) _).trans (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, WindowTowerLifts.node p (n3 i) = v := by simpa [WindowTowerLifts.nodes] using hv
    exact (ext i).symm ▸ hc i
  set U := hZ p (fun v => (n3 v : ℤ))
    (fun v => l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have cutU : cut W (thetaNNReal η l) U = q (ln A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂ := by
    have h6 : cut W (thetaNNReal η l) (hR p (NodesZeroTwoThree p) (lab (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        lab q (fun E => hiN η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) := hcut A₁ A₂ hA
    rw [← six, ← WindowTowerLifts.nodes_eq_nodesZeroTwoThree, ← hu, shiftq.label_node hA] at h6
    exact h6
  obtain ⟨uL, -, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hA 6)
  have nq : InInvariantPolarCone (cut W (thetaNNReal η l) U) := cutU ▸
    (N_box_var iL (hq.isNormalPoint₂.inN _ uL) (hq.isNormalPoint₂.eqv.fix uL) (hy.isNormalPoint₂.eqv.fix uA₂)).2 (hy.isNormalPoint₂.inN _ uA₂)
  have nU : InInvariantPolarCone U := by
    have := (hx.label_curve_near_digitModel hη' hG hA (NodesZeroTwoThree p) (CutLift.card_nodesZeroTwoThree hη').ge (CutLift.six_notMem hη')).2 0
    rw [hu, WindowTowerLifts.nodes_eq_nodesZeroTwoThree, six]
    simpa using this
  have fX : ∀ v : Fin 3, Fix (pair A₁ A₂) (l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => fix_box ((hx.isNormalPoint₂.eqv.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hA _)).1).mono
      (funOf_linearForm (LocalPeriod.funOf_fst _ _) (LocalPeriod.funOf_snd _ _) _))
      ((hl.isNormalPoint₂.eqv.fix uA₂).mono (LocalPeriod.funOf_snd _ _))
  have box := cut_box hA hi (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) fX 6) (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hc 6) (thetaNNReal η l) nU nq
  dsimp only [cutFiberAtSix]
  rw [add, ← cutU]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  have lt : ∀ v : Fin 3, nrm (l • L.G (j + 1) (ln A₁ A₂ (n3 v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤ 2 * l * t := by
    intro v
    have a := nrm_le hG'.isNormalPoint₂ (by simpa using hG'.le) (unif_pair_iff.1 (uniform_pair_linearForm_right hA (n3 v))).1 hj ht hN.ent.1
    have b := nrm_le up.1 up.2.2.1 uA₂ hj ht hN.ent.1
    refine (nrm_box_le _ _).trans ?_
    rw [nrm_smul, nrm_smul]
    nlinarith [l.2]
  have nU' : nrm U ≤ 6 * l * t := by
    refine (norm_integerNodeFiber_le p (threeNodes_injective_algebraicClosure hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (pair A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 := (mul_le_mul_of_nonneg_right hj' lp).trans hN.ent.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
  have hθ : (thetaNNReal η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have θH := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
