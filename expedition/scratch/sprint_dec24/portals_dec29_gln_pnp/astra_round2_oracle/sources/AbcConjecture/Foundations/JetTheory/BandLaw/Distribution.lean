module

public import AbcConjecture.Foundations.JetTheory.BandLaw.FixedPoints
public import AbcConjecture.Foundations.JetTheory.BandLaw.FrameClasses
import AbcConjecture.Foundations.JetTheory.BandLaw.Frame

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {j : ℕ}
variable [W.IsDense] {D : Digits W} {η l : ℝ} {G : UniformVariablePoint W j}

namespace BandLaw
omit [W.IsDense] in
theorem hR_pos {M : FiniteLengthSystem.{0} (Kb p)} (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, ip (z v) u ≤ ip (hR p C z s) u := by
  refine le_trans (le_of_eq ?_) (hInf_pos p _ _ _ u)
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun v _ => by rw [Function.leftInverse_invFun (rat p).injective v]

omit [W.IsDense] in
theorem planeLine_ne_zero (v : OnePoint (ZMod p)) : planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v ≠ 0 := by
  obtain ⟨g, hg, -⟩ := exists_fr_line (j := 0) v
  rw [← reduceVecModP_lineA (j := 0), ← hg]
  exact reduceVecModP_fr_ne g 0

omit [W.IsDense] in
theorem starSq_eq_norm_sq {M : FiniteLengthSystem.{0} (Kb p)} (B : Bands p M) (c : ℝ≥0) : B.starSq c = nrm (hR p Finset.univ
    (fun v => B.F (c • 1) (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2 := by
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  simp only [B.F_smul one c (planeLine_ne_zero _), Bands.starSq]

omit [W.IsDense] in
theorem unif_plane : Unif (pair (fE (eA 0 : AA p j)) (fE (eA 1 : AA p j))) :=
  (unif_fr (1 : FinitaryGLZModPow p j) (Fin.valEmbedding (n := 2))).comp (balanced_equiv (piFinTwoEquiv fun _ => _))

theorem digit_smul (c : ℝ≥0) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) {L : NameSampleSpace → ZMod (p ^ (j + 1))} (hL : Unif L) :
    dg D η l j c (c • γ) L = c • dg D η l j 1 γ L := by
  have e : levelDigitProfile η l j c (c • γ) = c • levelDigitProfile η l j 1 γ := by
    funext i μ
    simp only [levelDigitProfile, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp [mul_add, mul_assoc]
  rw [dg, e]
  have prof := isBoundedBorelProfile_levelDigitProfile (η := η) (l := l) (j := j) (ϱ := 1) hγ
  exact (digitSum_add prof prof c hL).2.1

def frameSumLabel (G : UniformVariablePoint W j) (c : ℝ≥0) : OnePoint (ZMod p) → W.M.F :=
  lab (fun L => c • fOf G L) (fun L => c • G.up (j + 1) L) (fE (eA 0)) (fE (eA 1))

omit [W.IsDense] in
theorem labF_eq_smul_box_smul (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    frameSumLabel G c v = c • fOf G (fE (lineA j v)) ⊞₂ c • G.up (j + 1) (fE (colineVector j v)) := by
  rw [fE_lineA_eq_lineV, fE_colineVector_eq_colineVar]
  rfl

variable (h : Par p η l) (hG : Good D η l j G)
include h hG

theorem nrm_curve_le (c : ℝ≥0) : nrm (hR p Finset.univ (frameSumLabel G c) OnePoint.infty) ^ 2 ≤
    2 * ((Finset.univ : Finset (OnePoint (ZMod p))).card * c) ^ 2 * (j * wd η) + (D.B ιE).starSq c := by
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  have eqv : ∀ {x : UniformVariablePoint W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  have near : ∀ {Ξ x y : W.M.F}, Near Ξ x y → Near Ξ (c • x) (c • y) := fun hn => by
    rw [Near, dRay_smul, hn, mul_zero]
  have zero : ∀ L, Unif L → dg D η l j c 0 L = c • dg D η l j 1 0 L := fun L hL => by
    rw [← digit_smul (γ := 0) c (IsBoundedBorelProfile.const 0) hL, _root_.smul_zero]
  have := (digit_label_curve_norm_le_and_shape (D := D) h (one.smul c) (eqv (hG.f_normalPoint h).eqv) (eqv (isNormalPoint_up_succ₃ h hG).eqv)
    (fun L hL => digit_smul (D := D) c one hL ▸ near (hG.f_near h hL).1)
    (fun L hL => zero L hL ▸ near (hG.f_near h hL).2)
    unif_plane Finset.univ OnePoint.infty).1
  rwa [starSq_eq_norm_sq, (curve_formula_nrm _).choose_spec.2.2 _ _ _ _ (indep_single zero_ne_one) _ (one.smul c), D.m_eq,
    D.m_log (by linarith [h.p7])]

theorem inFrameCone_smul (g : FinitaryGLZModPow p j) (i : ℕ) (c : ℝ≥0) : InFrameCone G g (Finsupp.single i c) (c • fOf G (fE (fr g i))) ∧
    InFrameCone G g (Finsupp.single i c) (c • G.up (j + 1) (fE (fr g i))) := by
  have eqv : ∀ {x : UniformVariablePoint W (j + 1)}, Eqv x → Eqv fun L => c • x L := fun hx g L hL => by
    rw [smul_comm, hx g L hL]
  refine ⟨inFrameCone_single h hG g i (eqv (hG.f_normalPoint h).eqv) ((hG.f_le_F h).smul c) fun L hL => ?_,
    inFrameCone_single h hG g i (eqv (isNormalPoint_up_succ₃ h hG).eqv) ((hG.read_up h j.le_succ).2.2.1.smul c) fun L hL => ?_⟩
  · rw [coneInner_smul_left, (hG.inner_fOf_up_and_inner_Cp_up h hL).1]
  · rw [coneInner_smul_left, coneInner_self, UniformVariablePoint.up, hG.nrm_sq h (hL.comp (balanced_red j.le_succ))]

theorem labF_mem_frame_class (c : ℝ≥0) (v : OnePoint (ZMod p)) :
    InFrameCone G 1 (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ)) (frameSumLabel G c v) := by
  obtain ⟨g, h₀, h₁, span⟩ := exists_fr_line (j := j) v
  have β : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single 1 (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, 1} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    rcases i with _ | _ | i <;> simp
  rw [labF_eq_smul_box_smul, ← h₀, ← h₁]
  exact ((inFrameCone_smul h hG g 0 c).1.box h hG (inFrameCone_smul h hG g 1 c).2).congr h hG
    (theta_span h hG g 1 _ _ span c _ _ β β)
end BandLaw

namespace InvMember
variable (O : InvMember D η l G) (h : Par p η l) (hG : Good D η l j G)
open BandLaw
include h hG

omit h hG [W.IsDense] in
def framePlaneLabel (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.T.N.F := c • (O.G' (colineVector j v) ⊞₂ O.G' (lineA j v))

theorem gr_labF_eq_box_labV (c : ℝ≥0) (v : OnePoint (ZMod p)) : O.Z.KeptAll (O.framePlaneLabel c v) ∧ O.gr (frameSumLabel G c v) =
    O.Z.F (c • 1) (planeLine₂ p (Finsupp.single 0 1) (Finsupp.single 1 1) v) ⊞₂ O.framePlaneLabel c v := by
  obtain ⟨g, h₀, h₁, -⟩ := exists_fr_line (j := j) v
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  have k₀ := O.keptAll_G h hG (reduceVecModP_fr_ne g 0)
  have k₁ := O.keptAll_G h hG (reduceVecModP_fr_ne g 1)
  have cone := O.Z.fibCone_keptAll.cone
  rw [O.Z.F_smul one c (planeLine_ne_zero v), ← reduceVecModP_lineA (j := j), framePlaneLabel, labF_eq_smul_box_smul, ← h₀, ← h₁]
  refine ⟨cone.smul c _ (cone.box _ k₁ _ k₀), ?_⟩
  obtain ⟨φ, hφ, hd⟩ := exists_form (reduceVecModP_fr_ne g 0)
  have opp := O.Z.opp one hφ hd
  rw [gr, (gr_frameConeClosure h hG O.T (subset_closure ⟨_, (inFrameCone_smul h hG g 0 c).1⟩)
    (subset_closure ⟨_, (inFrameCone_smul h hG g 1 c).2⟩)).2.1, O.T.gr_smul, O.T.gr_smul, ← smul_box, ← smul_box]
  congr 1
  rw [box_comm, box_comm (O.Z.F _ _),
    Par.assoc opp ((opp.keeps_iff _).1 (k₁ _ φ hφ hd)) ((opp.keeps_iff _).1 (k₀ _ φ hφ hd)),
    ← O.gr_f h hG (reduceVecModP_fr_ne g 0)]

theorem le_norm_sq_curve_labV (c : ℝ≥0) (C : Finset (OnePoint (ZMod p))) (s) :
    2 * (C.card * c) ^ 2 * (j * wd η) ≤ nrm (hR p C (O.framePlaneLabel c) s) ^ 2 := by
  have nV : nrm (O.gr (StandardFrameSum G 2)) ^ 2 = 2 * (j * wd η) := by
    rw [O.nrm_gr, ← coneInner_self, inner_Vd_self h hG, Nat.cast_ofNat]
  have G_V : ∀ a : AA p j, reduceVecModP a ≠ 0 → a.support ⊆ Finset.range 2 → j * wd η ≤ ip (O.gr (StandardFrameSum G 2)) (O.G' a) :=
    fun a ha ha' => by
      refine le_trans (ge_of_eq ?_) (O.inner_le_inner_gr _ _)
      rw [← subspacePoint_bot h hG, inner_subspacePoint_up h hG bot_le ha ha']
  have lab : ∀ v, c * nrm (O.gr (StandardFrameSum G 2)) ^ 2 ≤ ip (O.framePlaneLabel c v) (O.gr (StandardFrameSum G 2)) := fun v => by
    obtain ⟨g, h₀, h₁, -⟩ := exists_fr_line (j := j) v
    have := coneInner_box_superadditive (O.gr (StandardFrameSum G 2)) (O.G' (colineVector j v)) (O.G' (lineA j v))
    have := G_V _ (h₀ ▸ reduceVecModP_fr_ne g 0) (support_lineVector_subset v).1
    have := G_V _ (h₁ ▸ reduceVecModP_fr_ne g 1) (support_lineVector_subset v).2
    rw [framePlaneLabel, coneInner_smul_left, coneInner_comm, nV]
    exact mul_le_mul_of_nonneg_left (by linarith) c.2
  have pos := (Finset.card_nsmul_le_sum C _ _ fun v _ => lab v).trans ((hR_pos C _ s _).trans
    ((le_abs_self _).trans (abs_coneInner_le _ _)))
  rw [mul_right_comm, mul_assoc 2, mul_comm (j * wd η), ← mul_assoc, mul_right_comm, ← nV, mul_comm, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (by positivity) (nrm_nonneg _)) ?_ 2
  rcases (nrm_nonneg (O.gr (StandardFrameSum G 2))).eq_or_lt with e | e
  · rw [← e, mul_zero]
    exact nrm_nonneg _
  · refine le_of_mul_le_mul_right ?_ e
    rw [nsmul_eq_mul] at pos
    linarith

theorem starSq_le (c : ℝ≥0) : O.Z.starSq c ≤ (D.B ιE).starSq c := by
  have one : IsBoundedBorelProfile p 1 := IsBoundedBorelProfile.const 1
  have le := nrm_curve_le h hG c
  obtain ⟨split, orth⟩ := O.Z.curve_formula (indep_single zero_ne_one) (one.smul c) Finset.univ (O.framePlaneLabel c)
    (fun v _ => (O.gr_labF_eq_box_labV h hG c v).1) OnePoint.infty
  rw [← O.nrm_gr, gr, gr_curveFiber h hG O.T _ fun v _ => labF_mem_frame_class h hG c v, funext fun v => (O.gr_labF_eq_box_labV h hG c v).2, split,
    nrm_box_sq, orth, ← starSq_eq_norm_sq] at le
  linarith [O.le_norm_sq_curve_labV h hG c Finset.univ OnePoint.infty]

theorem law : O.Z.m = logMeasure₂ p := by
  rw [← D.m_log (by linarith [h.p7]), ← D.m_eq ιE]
  refine O.Z.m_eq_of_le _ ?_ (O.starSq_le h hG)
  rw [← measureReal_eq_measureReal_iff, O.mass_m h hG, D.m_eq, D.m_mass.2.2]
end InvMember

end AbcFoundations.JetTheory
