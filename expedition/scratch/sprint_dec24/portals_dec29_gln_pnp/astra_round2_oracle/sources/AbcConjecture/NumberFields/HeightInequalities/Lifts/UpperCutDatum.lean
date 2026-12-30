import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings
import AbcConjecture.Foundations.JetTheory.WindowStep.Lifts
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.IntegerNodes
import AbcConjecture.Foundations.JetTheory.MeetLift

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

namespace CutDatumUpper
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} {η l : ℝ}

omit [W.IsDense] in
theorem le_F (L : Levels D η l) (j : ℕ) : ShiftLe (L.G j) (FZ W) := by
  cases j with
  | zero => rw [L.zero]; intro E E' _; rfl
  | succ k =>
    obtain ⟨O, hG', -, -⟩ := L.step k
    simpa using hG'.le

theorem meet_le (h : JetTheory.Par p η l) (L : Levels D η l) (j : ℕ) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    IsNormalPoint (meet W l.toNNReal fun E => ρ • L.q j E) ∧
      ShiftLe (meet W l.toNNReal fun E => ρ • L.q j E) fun E => l.toNNReal • L.G (j + 1) E := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hm := O.meet_lift h hG hq hρ
  obtain ⟨S, -, hA, hS⟩ := WindowStep.lift_label h hG hG' (x := L.G (j + 1)) (Or.inr rfl)
  refine ⟨hm.isNormalPoint₂, hm.mono h hG hS le_rfl fun μ _ => ?_⟩
  by_cases hμ : μ ∈ win η l
  · rw [Set.indicator_of_mem (hA hμ)]
    exact inf_le_left
  · have : psi η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.psi_le μ).2.1 e))
    simp [this]


omit [NeZero p] [W.IsDense] in
private theorem label_node₂ {j : ℕ} (x y : UniformVariablePoint W (j + 1)) (A₁ A₂ : NameSampleSpace → ZMod (p ^ (j + 1))) {s : ℕ} (hs : s < p) :
    lab x y A₁ A₂ (WindowTowerLifts.node p s) = x (ln A₁ A₂ s) ⊞₂ y A₂ := by
  have e : ((s : ZMod p)).val = s := ZMod.val_cast_of_lt hs
  simp only [lab, WindowTowerLifts.node, Int.cast_natCast]
  have hl : ln A₁ A₂ (s : ℤ) = fun ω => A₁ ω + (s : ZMod (p ^ (j + 1))) * A₂ ω := funext fun ω => by simp [ln]
  simp only [planeLine, colineVar, e, hl]

omit [Fact p.Prime] [NeZero p] [W.IsDense] in
private theorem log_le {j n : ℕ} (hp : 1 ≤ p) (hj : j < n) {t : ℝ} (hn : n * Real.log p ≤ t ^ 2) :
    (j + 1) * Real.log p ≤ t ^ 2 := by
  have : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  have lp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp)
  nlinarith

def labels (L : Levels D η l) (j : ℕ) (A₁ A₂ : NameSampleSpace → ZMod (p ^ (j + 1))) (v : Fin 3) : W.M.F :=
  l.toNNReal • fOf (L.G j) (ln A₁ A₂ (n3 v)) ⊞₂ l.toNNReal • (L.G j).up (j + 1) A₂

theorem split (h : JetTheory.Par p η l) (L : Levels D η l) {j n : ℕ} (hp : 7 ≤ p) (hj : j < n) {t : ℝ}
    (hn : n * Real.log p ≤ t ^ 2) (ht : 0 ≤ t) (hθ : (thetaNNReal η l : ℝ) ≤ 2 * l) {Δ : Type} (A₁ A₂ : NameSampleSpace → ZMod (p ^ (j + 1)))
    (Z : NameSampleSpace → Δ) (c : Fin 3 → W.M.F) (hE : Unif (pair A₁ A₂)) (hi : Indep (pair A₁ A₂) Z) (hc : ∀ v, Fix Z (c v)) :
    dist (cutFiberAtSix (thetaNNReal η l) fun v => labels L j A₁ A₂ v ⊞₂ c v)
      ((L.q j (ln A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂) ⊞₂ cutFiberAtSix (thetaNNReal η l) c) ^ 2 ≤
        20 * l * t * nrm (pr0 (cutFiberAtSix (thetaNNReal η l) c)) := by
  obtain ⟨O, hG', hq, -⟩ := L.step j
  have hG := L.good j
  have hl : 0 ≤ l := by linarith [h.l2]
  obtain ⟨S, hS, hA, hx⟩ := WindowStep.lift_label h hG hG' (x := fOf (L.G j)) (Or.inl rfl)
  obtain ⟨inN, cutEq⟩ := WindowStep.curve_six h hG hq hS hA hx hE
  set x := labels L j A₁ A₂ with hxdef
  set X := lab (fun E => l.toNNReal • fOf (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂
  have lt : ∀ v : Fin 3, n3 v < p := fun v => by fin_cases v <;> simp [n3] <;> omega
  have labX : ∀ v : Fin 3, X (WindowTowerLifts.node p (n3 v)) = x v := fun v => by
    exact label_node₂ (fun E => l.toNNReal • fOf (L.G j) E) (fun E => l.toNNReal • (L.G j).up (j + 1) E) A₁ A₂ (lt v)
  set c' := Function.extend (fun v : Fin 3 => WindowTowerLifts.node p (n3 v)) c fun _ => 0
  have ext : ∀ v, c' (WindowTowerLifts.node p (n3 v)) = c v :=
    (WindowTowerLifts.node_injective (WindowTowerLifts.threeNodes_injective_zmod hp)).extend_apply c _
  have six : WindowTowerLifts.node p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [WindowTowerLifts.node]
  have hx₁ : hZ p (fun v => (n3 v : ℤ)) x 6 = hR p (NodesZeroTwoThree p) X (6 : ZMod p) := by
    rw [WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber labX, WindowTowerLifts.nodes_eq_nodesZeroTwoThree, six]
  have hc₁ : hZ p (fun v => (n3 v : ℤ)) c 6 = hR p (NodesZeroTwoThree p) c' (6 : ZMod p) := by
    rw [WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber ext, WindowTowerLifts.nodes_eq_nodesZeroTwoThree, six]
  have hy : ∀ v ∈ NodesZeroTwoThree p, Fix Z (c' v) := fun v hv => by
    rw [← WindowTowerLifts.nodes_eq_nodesZeroTwoThree] at hv
    obtain ⟨i, rfl⟩ : ∃ i, WindowTowerLifts.node p (n3 i) = v := by simpa [WindowTowerLifts.nodes] using hv
    exact (ext i).symm ▸ hc i
  have box := hx.curve_box_indep h hG hE (NodesZeroTwoThree p) hi c' hy (6 : ZMod p)
  have hsum : hZ p (fun v => (n3 v : ℤ)) (fun v => x v ⊞₂ c v) 6 =
      hZ p (fun v => (n3 v : ℤ)) x 6 ⊞₂ hZ p (fun v => (n3 v : ℤ)) c 6 := by
    rw [hx₁, hc₁, ← box, WindowTowerLifts.integerNodeFiber_eq_rationalNodeFiber (w := fun s => X s ⊞₂ c' s) (fun v => by simp only [labX, ext]),
      WindowTowerLifts.nodes_eq_nodesZeroTwoThree, six]
  set u₁ := hZ p (fun v => (n3 v : ℤ)) x 6
  set u₂ := hZ p (fun v => (n3 v : ℤ)) c 6
  have uE₂ := (unif_pair_iff.1 hE).2.1
  have fG : Fix A₂ ((L.G j).up (j + 1) A₂) := (O.lift_G h hG).isNormalPoint₂.eqv.fix uE₂
  have fx : ∀ v, Fix (pair A₁ A₂) (x v) := fun v => LocalCut.fix_box
    (LocalCut.fix_smul (((O.lift_f h hG).isNormalPoint₂.eqv.fix (unif_pair_iff.1 (uniform_pair_linearForm_right hE _)).1).mono
      (funOf_linearForm (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.snd e) _)) _) (LocalCut.fix_smul (fG.mono fun _ _ e => congrArg Prod.snd e) _)
  have cut₁ : cut W (thetaNNReal η l) u₁ = L.q j (ln A₁ A₂ 6) ⊞₂ hiN η l • (L.G j).up (j + 1) A₂ := by
    rw [hx₁]
    refine cutEq.trans ?_
    have e := label_node₂ (L.q j) (fun E => WindowUpperEndNNReal η l • (L.G j).up (j + 1) E) A₁ A₂ (s := 6) (by omega)
    simp only [Nat.cast_ofNat] at e
    rw [← six]
    exact e
  obtain ⟨uL, -, iL⟩ := unif_pair_iff.1 (uniform_pair_linearForm_right hE 6)
  have inN₁ : InInvariantPolarCone u₁ := by rw [hx₁]; exact inN
  have inN₂ : InInvariantPolarCone (cut W (thetaNNReal η l) u₁) := by
    rw [cut₁]
    exact (N_box_var iL (hq.isNormalPoint₂.inN _ uL) (hq.isNormalPoint₂.eqv.fix uL) (LocalCut.fix_smul fG _)).2
      (((O.lift_G h hG).isNormalPoint₂.inN _ uE₂).smul _)
  have key := cut_box hE hi (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) fx 6) (fix_integerNodeFiber (threeNodes_injective_algebraicClosure hp) hc 6) (thetaNNReal η l) inN₁ inN₂
  rw [cut₁] at key
  have hlog := log_le (by omega) hj hn
  have nF : ∀ {y : UniformVariablePoint W (j + 1)}, IsNormalPoint y → ShiftLe y (FZ W) → ∀ E, Unif E → nrm (y E) ≤ t := fun hy hle E hE' =>
    (nrm_le_of_le hy hle hE').trans (by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      push_cast
      exact (Real.sqrt_le_sqrt hlog).trans (Real.sqrt_sq ht).le)
  have nx : ∀ v, nrm (x v) ≤ 2 * l * t := fun v => by
    refine (LocalCut.nrm_box_le _ _).trans ?_
    rw [nrm_smul, nrm_smul, Real.coe_toNNReal _ hl]
    have a := nF (O.lift_f h hG).isNormalPoint₂ (by simpa using (O.lift_f h hG).le) _ (unif_pair_iff.1 (uniform_pair_linearForm_right hE (n3 v))).1
    have b := nF (O.lift_G h hG).isNormalPoint₂ (by simpa using (O.lift_G h hG).le) _ uE₂
    nlinarith
  have hu₁ : nrm u₁ ≤ 6 * l * t := (norm_integerNodeFiber_le p (threeNodes_injective_algebraicClosure hp) x 6).trans (by
    rw [Fin.sum_univ_three]
    linarith [nx 0, nx 1, nx 2])
  have hH : √(H (pair A₁ A₂)) ≤ 3 / 2 * t := by
    refine (Real.sqrt_le_sqrt ?_).trans (Real.sqrt_sq (by positivity)).le
    rw [hE.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hθH : (thetaNNReal η l : ℝ) * √(H (pair A₁ A₂)) ≤ 2 * l * (3 / 2 * t) :=
    mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  change dist (cut W (thetaNNReal η l) (hZ p (fun v => (n3 v : ℤ)) (fun v => x v ⊞₂ c v) 6)) _ ^ 2 ≤ _
  rw [hsum]
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  nlinarith [mul_nonneg hl ht]

end CutDatumUpper
theorem cutDatumUpper : CutDatumUpper := by
  intro p _ _ W _ n j l ρ t J η D L hN h hj hρ
  have hl : ((l : ℝ)).toNNReal = l := Real.toNNReal_coe
  obtain ⟨O, -, hq, -⟩ := L.step j
  have hG := L.good j
  obtain ⟨nm, nm₂⟩ := CutDatumUpper.meet_le h L j hρ
  rw [hl] at nm nm₂
  refine ⟨⟨⟨(O.lift_f h hG).isNormalPoint₂, hG.isNormalPoint₂, hq.isNormalPoint₂⟩, ⟨by simpa using (O.lift_f h hG).le, CutDatumUpper.le_F L j, hq.le⟩,
    fun A₁ A₂ Z c hE hi hc => ?_⟩, nm, nm₂⟩
  have e := CutDatumUpper.split h L hN.seven hj hN.ent.1 (by linarith [hN.ent.2.1]) (by exact_mod_cast hN.le.1)
    A₁ A₂ Z c hE hi hc
  simpa only [CutDatumUpper.labels, hl] using e

end AbcNumberFields.E.LiftsP
