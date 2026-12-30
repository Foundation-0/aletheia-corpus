module

public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Frames
public import AbcConjecture.Foundations.JetTheory.LiftByCutting.Bands
public import AbcConjecture.Foundations.JetTheory.LiftLabels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.CutLift
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ} {η l : ℝ}

theorem digit_val₂ (c : ZMod p) : dig p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have : c.val < p ^ (j + 1) := (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [dig, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem digit_one : dig p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  simpa [ZMod.val_one] using digit_val₂ (p := p) (j := j) 1
theorem reduceVecModP_add (a b : AA p j) : reduceVecModP (a + b) = reduceVecModP a + reduceVecModP b := Finsupp.ext fun l => digit_zero_add (a l) (b l)
theorem reduceVecModP_smul (c : ZMod (p ^ (j + 1))) (a : AA p j) : reduceVecModP (c • a) = dig p 0 c • reduceVecModP a :=
  Finsupp.ext fun l => digit_zero_mul c (a l)
theorem indep_fr (g : FinitaryGLZModPow p j) {a b : ℕ} (h : a ≠ b) : LinearIndependent (ZMod p) ![reduceVecModP (fr g a), reduceVecModP (fr g b)] := by
  obtain ⟨c, -, hc, -⟩ := exists_finitaryGL_reduction (p := p) (n := j)
  have := (indep_single (p := p) h).map' (c g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  funext i
  fin_cases i <;> simp [← hc, reduceVecModP_eA]
theorem reduceVecModP_fr_ne (g : FinitaryGLZModPow p j) (a : ℕ) : reduceVecModP (fr g a) ≠ 0 := (indep_fr g a.succ_ne_self.symm).ne_zero 0
omit [Fact p.Prime] in
theorem funOf_of_mem_frameSpan {g : FinitaryGLZModPow p j} {a b : ℕ} {x : AA p j} (h : x ∈ Sp g {a, b}) :
    FunOf (fE x) (pair (fE (fr g a)) (fE (fr g b))) := by
  rw [Sp, Finset.coe_pair, Set.image_pair, Submodule.mem_span_pair] at h
  obtain ⟨c, c', rfl⟩ := h
  rw [fE, form_add, form_smul, form_smul]
  exact funOf_comp (pair (fE (fr g a)) (fE (fr g b))) fun y => c * y.1 + c' * y.2

abbrev cv (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def linePairMatrix (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, cv j (6 : ZMod p); 1, cv j (2 : ZMod p)]
theorem isUnit_62 (h : Par p η l) : IsUnit (cv j (6 : ZMod p) - cv j (2 : ZMod p)) := by
  rw [isUnit_iff_digit_zero_ne_zero]
  intro e
  have := digit_zero_add (cv j (6 : ZMod p) - cv j (2 : ZMod p)) (cv j (2 : ZMod p))
  rw [e, sub_add_cancel, digit_val₂, digit_val₂] at this
  exact four_ne h (by linear_combination this)
theorem isUnit_linePairMatrix (h : Par p η l) : IsUnit (linePairMatrix p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, linePairMatrix, Matrix.det_fin_two_of]
  simpa using (isUnit_62 h).neg

structure Base (g : FinitaryGLZModPow p j) : Prop where
  six : fr g 0 + cv j (6 : ZMod p) • fr g 1 = eA 0
  two : fr g 0 + cv j (2 : ZMod p) • fr g 1 = eA 1
  sp : Sp g {0, 1} = Sp 1 {0, 1}

theorem exists_base (h : Par p η l) : ∃ g : FinitaryGLZModPow p j, Base g := by
  obtain ⟨k, hk⟩ := exists_frame (p := p) (n := j)
    ![eA 0 + cv j (6 : ZMod p) • eA 1, eA 0 + cv j (2 : ZMod p) • eA 1] (by
      have : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : Vec p) + (6 : ZMod p) • Finsupp.single 1 1,
          Finsupp.single 0 1 + (2 : ZMod p) • Finsupp.single 1 1] := by
        rw [LinearIndependent.pair_iff]
        intro s t e
        have e₀ : s + t = 0 := by simpa using DFunLike.congr_fun e 0
        have e₁ : s * 6 + t * 2 = 0 := by simpa using DFunLike.congr_fun e 1
        have : s = 0 := (mul_eq_zero.1 (by linear_combination e₁ - 2 * e₀ : 4 * s = 0)).resolve_left (four_ne h)
        exact ⟨this, by simpa [this] using e₀⟩
      convert this using 1
      funext i
      fin_cases i <;> simp only [reduceVecModP_add, reduceVecModP_smul, reduceVecModP_eA, digit_val₂, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]) Fin.valEmbedding
  have six : fr k⁻¹ 0 + cv j (6 : ZMod p) • fr k⁻¹ 1 = eA 0 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 0).symm
  have two : fr k⁻¹ 0 + cv j (2 : ZMod p) • fr k⁻¹ 1 = eA 1 := by
    rw [← _root_.map_smul, ← map_add]
    exact k.1.symm_apply_eq.2 (hk 1).symm
  refine ⟨k⁻¹, six, two, sp_eq ?_ ?_⟩
  · obtain ⟨u, hu⟩ := isUnit_62 (j := j) h
    have m₁ : fr k⁻¹ 1 ∈ Sp (1 : FinitaryGLZModPow p j) {0, 1} := by
      have : fr k⁻¹ 1 = (u⁻¹ : (ZMod (p ^ (j + 1)))ˣ).1 • (eA 0 - eA 1) := by
        rw [← six, ← two, add_sub_add_left_eq_sub, ← sub_smul, ← hu, smul_smul, Units.inv_mul, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (sub_mem (mem_frameSpan 1 (l := 0) (by simp)) (mem_frameSpan 1 (l := 1) (by simp)))
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨eq_sub_of_add_eq six ▸ sub_mem (mem_frameSpan 1 (l := 0) (by simp)) (Submodule.smul_mem _ _ m₁), m₁⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨show eA 0 ∈ _ from six ▸ add_mem (mem_frameSpan _ (by simp)) (Submodule.smul_mem _ _ (mem_frameSpan _ (by simp))),
      show eA 1 ∈ _ from two ▸ add_mem (mem_frameSpan _ (by simp)) (Submodule.smul_mem _ _ (mem_frameSpan _ (by simp)))⟩

namespace Base
variable {g : FinitaryGLZModPow p j} (hg : Base g)
include hg
theorem vE_zero_eq_frame_add_six_mul : vE p j 0 = fun ω => fE (fr g 0) ω + cv j (6 : ZMod p) * fE (fr g 1) ω := by
  rw [vE, ← hg.six, fE, form_add, form_smul]
theorem vE_one_eq_frame_add_two_mul : vE p j 1 = fun ω => fE (fr g 0) ω + cv j (2 : ZMod p) * fE (fr g 1) ω := by
  rw [vE, ← hg.two, fE, form_add, form_smul]
theorem lin_zero : lin (linePairMatrix p j 0) ![fE (fr g 0), fE (fr g 1)] = vE p j 0 := by
  rw [hg.vE_zero_eq_frame_add_six_mul]; funext ω; simp [lin, linePairMatrix]
theorem lin_one : lin (linePairMatrix p j 1) ![fE (fr g 0), fE (fr g 1)] = vE p j 1 := by
  rw [hg.vE_one_eq_frame_add_two_mul]; funext ω; simp [lin, linePairMatrix]
theorem funOf : FunOf (pair (fE (fr g 0)) (fE (fr g 1))) (vP p j 0 1) := fun a b e =>
  Prod.ext (funOf_of_mem_frameSpan (g := 1) (hg.sp ▸ mem_frameSpan g (by simp)) a b e) (funOf_of_mem_frameSpan (g := 1) (hg.sp ▸ mem_frameSpan g (by simp)) a b e)
theorem line_six : planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  rw [← reduceVecModP_eA (j := j), ← hg.six, reduceVecModP_add, reduceVecModP_smul, digit_val₂]; rfl
theorem line_two : planeLine₂ p (reduceVecModP (fr g 0)) (reduceVecModP (fr g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  rw [← reduceVecModP_eA (j := j), ← hg.two, reduceVecModP_add, reduceVecModP_smul, digit_val₂]; rfl
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem unif_mid {a : NameSampleSpace → Γ} {b : NameSampleSpace → Δ} {c : NameSampleSpace → Θ} (h : Unif (pair (pair a b) c)) : Unif (pair b (pair a c)) :=
  unif_bij h (f := fun x => (x.1.2, x.1.1, x.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => ((x.2.1, x.1), x.2.2), fun _ => rfl, fun _ => rfl⟩)

theorem shift_beside [W.IsDense] [AddCommGroup Γ] {x : (NameSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : ShiftLe x fun E => ϱ • FZ W E) {L A : NameSampleSpace → Γ} {Y : NameSampleSpace → Δ} (h : Unif (pair (pair L Y) A)) {y : W.M.F}
    (hN : InInvariantPolarCone y) (hy : Fix Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • FZ W A = (y ⊞₂ x L) ⊞₂ ϱ • FZ W A := by
  obtain ⟨-, u, i⟩ := unif_pair_iff.1 (unif_mid h)
  obtain ⟨uL, uA, -⟩ := unif_pair_iff.1 u
  have fA : Fix (pair L A) (ϱ • FZ W A) := ((cone_fix A).1.smul ϱ _ (fix_varFiltration uA.1)).mono (funOf_snd L A)
  rw [← (N_cancel_var i hN hy ((hx.fix (unif_pair_iff.1 (unif_add u)).1).mono
      (funOf_comp (pair L A) fun x => x.1 + x.2)) fA).2,
    ← (N_cancel_var i hN hy ((hx.fix uL).mono (funOf_fst L A)) fA).2, hle L A u]
end Shift

variable {D : Digits W} {G : UniformVariablePoint W j}
structure Curve (O : InvMember D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : Fix (vP p j 0 1) u
  inU : InFrameCone G 1 (indicatorWeight {0, 1} c) u
  gr : O.gr u = c • (O.G' (eA 0) ⊞₂ O.G' (eA 1)) ⊞₂ (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  near : Near (xi₂ W j) u (dg D η l j c a (vE p j 0) ⊞₂ dg D η l j c a' (vE p j 1))
  shift : ∃ τ : Ren, variableMap₂ τ (vE p j 0) = (fun ω => vE p j 0 ω + vE p j 2 ω) ∧
    variableMap₂ τ (vE p j 1) = (fun ω => vE p j 1 ω + vE p j 2 ω) ∧ variableMap₂ τ (vE p j 2) = vE p j 2 ∧
    τ • (c • FZ W (vE p j 2) ⊞₂ u) = c • FZ W (vE p j 2) ⊞₂ u

theorem unif_three : Unif (pair (vP p j 0 1) (vE p j 2)) :=
  ((gen_two zero_ne_one).pair (gen_carryVariable 2) (by simp [namePair, nE_inj])).unif

variable [W.IsDense] (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
include h hG
theorem gr_V (g : FinitaryGLZModPow p j) {a b : ℕ} (hab : a ≠ b) : O.G' (fr g a) ⊞₂ O.G' (fr g b) = O.gr (FrameBlockSum G g {a, b}) := by
  rw [FrameBlockSum, finsetBox_pair hab]
  exact (gr_frameConeClosure h hG O.T (mem_frameConeClosure_of_inU ((O.lift_G h hG).inU h hG g a))
    (mem_frameConeClosure_of_inU ((O.lift_G h hG).inU h hG g b))).2.1.symm

variable {O}
theorem curve {γp γm : ℝ → ℝ≥0} (hb : CurveProfiles p η l γp γm) {S : Set ℝ} (hS : MeasurableSet S) {x : UniformVariablePoint W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : FinitaryGLZModPow p j} (hg : Base g) :
    Curve O (three p l) (S.indicator γp) (S.indicator γm) (hR p (NodesZeroTwoThree p)
      (lab x (fun E => l.toNNReal • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1))) (6 : ZMod p)) := by
  have hE := unif_plane g zero_ne_one
  have ny := isNormalPoint_smul (O.lift_G h hG).isNormalPoint₂ l.toNNReal
  have fix : ∀ v : OnePoint (ZMod p), Fix (pair (fE (fr g 0)) (fE (fr g 1)))
      (lab x (fun E => l.toNNReal • G.up (j + 1) E) (fE (fr g 0)) (fE (fr g 1)) v) := fun v =>
    (fix_pair hx.isNormalPoint₂.eqv ny.eqv (unif_line hE v).1).mono (unif_line hE v).2.1
  refine ⟨((fibCone_fix _).fib _ _ _ fun v _ => fix v).mono hg.funOf, inFrameCone_of_frameSpan_eq h hG hg.sp ?_, ?_, ?_, ?_⟩
  · have := InFrameCone.fib h hG (NodesZeroTwoThree p) (fun v _ => (hx.label_inU_and_image h hG g v).1) (6 : ZMod p)
    convert this using 1
    rw [indicatorWeight_pair zero_ne_one, three, Finset.sum_const, smul_add, Finsupp.smul_single, Finsupp.smul_single]
    simp
  · rw [hx.gr_rationalNodeFiber h hG, hb.curve _ _ _ _ (indep_fr g zero_ne_one) S hS, hg.line_six, hg.line_two,
      gr_V O h hG g zero_ne_one, VB_eq_of_span_frame_eq h hG g 1 _ _ hg.sp, ← gr_V O h hG 1 zero_ne_one]
    rfl
  · have n₁ := (hx.label_curve_near_digitModel h hG hE (NodesZeroTwoThree p) (card_nodesZeroTwoThree h).ge (six_notMem h)).1
    have n₂ := chart_two D (by linarith [h.p7]) hE (isUnit_linePairMatrix h)
      (isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := three p l) (hb.hp.indicator hS))
      (isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := three p l) (hb.hm.indicator hS))
    have e := (residueRay_frame_invariant (W := W) (unif_vec hE) _ (isUnit_linePairMatrix h)).1
    rw [XiV, XiV, finsetBox_fin_two, finsetBox_fin_two, hg.lin_zero, hg.lin_one] at e
    rw [hb.digits D h hS _ hE, XiV, finsetBox_fin_two] at n₁
    rw [hg.lin_zero, hg.lin_one] at n₂
    simp only [linePairMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, digit_one, digit_val₂] at n₂
    rw [xi₂, e]
    exact near_trans n₁ (near_symm n₂)
  · obtain ⟨-, uA, iA⟩ := unif_pair_iff.1 (unif_three (p := p) (j := j))
    have i := iA.mono hg.funOf fun _ _ e => e
    have u₃ := unif_pair_iff.2 ⟨hE, uA, i⟩
    obtain ⟨uX, -, iX⟩ := unif_pair_iff.1 (u₃.comp (balanced_equiv (Equiv.prodAssoc _ _ _)) :
      Unif (pair (fE (fr g 0)) (pair (fE (fr g 1)) (vE p j 2))))
    obtain ⟨τ, t₁, t₂⟩ := exists_shear uX iX fun z => Equiv.addRight z.2
    have tX : ∀ ω, fE (fr g 0) (τ.1.symm ω) = fE (fr g 0) ω + vE p j 2 ω := congrFun t₁
    have tY : ∀ ω, fE (fr g 1) (τ.1.symm ω) = fE (fr g 1) ω := fun ω => congrArg Prod.fst (congrFun t₂ ω)
    have tA : variableMap₂ τ (vE p j 2) = vE p j 2 := funext fun ω => congrArg Prod.snd (congrFun t₂ ω)
    refine ⟨τ, ?_, ?_, tA, ?_⟩
    · rw [hg.vE_zero_eq_frame_add_six_mul]; funext ω; simp only [Function.comp_apply, tX, tY]; ring
    · rw [hg.vE_one_eq_frame_add_two_mul]; funext ω; simp only [Function.comp_apply, tX, tY]; ring
    rw [box_comm, three, ← rationalNodeFiber_box_smul_FZ uA i.symm _ _ fun v _ => fix v]
    refine (fibCone_fixed {τ}).fib _ _ _ (fun v hv _ e => ?_) τ rfl
    obtain ⟨s, -, rfl⟩ := Finset.mem_map.1 hv
    obtain ⟨uL, fL, -⟩ := unif_line hE (s : OnePoint (ZMod p))
    obtain ⟨uL₁, uL₂, -⟩ := unif_pair_iff.1 uL
    have tL : variableMap₂ τ (planeLine (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p))) =
        fun ω => planeLine (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p)) ω + vE p j 2 ω := by
      funext ω; simp only [planeLine, Function.comp_apply, tX, tY]; ring
    rw [e, Function.Embedding.coeFn_mk, lab, g_box, g_box, hx.isNormalPoint₂.eqv τ _ uL₁, ny.eqv τ _ uL₂, smul_comm, smul_varFiltration τ uA.1,
      tA, tL, show variableMap₂ τ (colineVar (fE (fr g 0)) (fE (fr g 1)) (s : OnePoint (ZMod p))) = _ from funext tY,
      box_comm (x _), box_comm (x _)]
    exact shift_beside hx.isNormalPoint₂.eqv hx.le (unif_pair_iff.2 ⟨uL, uA, i.mono fL fun _ _ e => e⟩) (ny.inN _ uL₂)
      (ny.eqv.fix uL₂)

end AbcFoundations.JetTheory.CutLift
