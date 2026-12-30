module

public import AbcConjecture.Foundations.HarderNarasimhan.HarderNarasimhanCurves

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
namespace StrongCurve
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem con_sub_con_le (s : OnePoint K) (z z' : M.F) (ξ ξ' : CurveFiltration Λ M) :
    CurveFiltration.con s z ξ - CurveFiltration.con s z' ξ' ≤ dist z z' * nrm ξ + nrm z' * dist ξ ξ' := by
  linarith [CurveFiltration.con_lip ξ s z z', CurveFiltration.con_lip_right ξ ξ' s z']

theorem tendsto_con {α : Type*} {l : Filter α} (s : OnePoint K) {z : α → M.F} {y : M.F} {ξ : α → CurveFiltration Λ M}
    {η : CurveFiltration Λ M} (hz : Tendsto z l (𝓝 y)) (hξ : Tendsto ξ l (𝓝 η)) :
    Tendsto (fun i => CurveFiltration.con s (z i) (ξ i)) l (𝓝 (CurveFiltration.con s y η)) := by
  have up : Tendsto (fun i => CurveFiltration.con s y η + (dist (z i) y * nrm (ξ i) + nrm y * dist (ξ i) η)) l
      (𝓝 (CurveFiltration.con s y η + (dist y y * nrm η + nrm y * dist η η))) := by
    unfold nrm
    exact (((hz.dist tendsto_const_nhds).mul (hξ.dist tendsto_const_nhds)).add
      ((hξ.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => CurveFiltration.con s y η - (dist y (z i) * nrm η + nrm (z i) * dist η (ξ i))) l
      (𝓝 (CurveFiltration.con s y η - (dist y y * nrm η + nrm y * dist η η))) := by
    unfold nrm
    exact (((tendsto_const_nhds.dist hz).mul_const _).add
      ((hz.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hξ))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [con_sub_con_le s y (z i) η (ξ i)]) fun i => by linarith [con_sub_con_le s (z i) y (ξ i) η]

theorem tendsto_cone_inner {α X : Type*} [MetricSpace X] [HCone X] {l : Filter α} {x y : α → X} {a b : X}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) : Tendsto (fun i => ip (x i) (y i)) l (𝓝 (ip a b)) := by
  unfold ip nrm
  exact ((((hx.dist tendsto_const_nhds).pow 2).add ((hy.dist tendsto_const_nhds).pow 2)).sub
    ((hx.dist hy).pow 2)).div_const 2

variable {N : Finset (OnePoint K)} {z : ℕ → OnePoint K → M.F} {y : OnePoint K → M.F} {h : ℕ → CurveFiltration Λ M}

theorem cauchySeq_of_isHarderNarasimhan (H : ∀ n, CurveFiltration.IsHarderNarasimhan₂ N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v))) :
    CauchySeq h := by
  have sum : Tendsto (fun m : ℕ × ℕ => ∑ v ∈ N, dist (z m.1 v) (z m.2 v)) atTop (𝓝 (∑ v ∈ N, dist (y v) (y v))) :=
    tendsto_finsetSum N fun v hv =>
      ((hz v hv).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_fst)).dist
        ((hz v hv).comp (prod_atTop_atTop_eq (α := ℕ) (β := ℕ) ▸ tendsto_snd))
  simp only [dist_self, Finset.sum_const_zero] at sum
  exact cauchySeq_iff_tendsto_dist_atTop_0.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (H m.1).dist_le (H m.2)) sum)

theorem isHarderNarasimhan_of_tendsto (H : ∀ n, CurveFiltration.IsHarderNarasimhan₂ N (z n) (h n)) (hz : ∀ v ∈ N, Tendsto (z · v) atTop (𝓝 (y v)))
    {g : CurveFiltration Λ M} (hg : Tendsto h atTop (𝓝 g)) : CurveFiltration.IsHarderNarasimhan₂ N y g := by
  have le : ∀ ξ : CurveFiltration Λ M, ξ.HasFiniteCurveDegree → CurveFiltration.Deg N y ξ ≤ ip ξ g := fun ξ hξ =>
    le_of_tendsto_of_tendsto' ((tendsto_finsetSum N fun v hv =>
      tendsto_con v (hz v hv) tendsto_const_nhds).sub_const ξ.dg) (tendsto_cone_inner tendsto_const_nhds hg)
      fun n => (H n).le ξ hξ
  have dg : Tendsto (fun n => (h n).dg) atTop (𝓝 (∑ v ∈ N, CurveFiltration.con v (y v) g - ip g g)) := by
    refine ((tendsto_finsetSum N fun v hv => tendsto_con v (hz v hv) hg).sub (tendsto_cone_inner hg hg)).congr fun n => ?_
    have := (H n).eq
    rw [CurveFiltration.Deg] at this
    rw [coneInner_self]
    linarith
  have Dg : Tendsto (fun n => (h n).IntegratedDegree) atTop (𝓝 (ENNReal.ofReal (∑ v ∈ N, CurveFiltration.con v (y v) g - ip g g))) :=
    (ENNReal.tendsto_ofReal dg).congr fun n => ENNReal.ofReal_toReal (H n).fin
  have lsc := (g.curveDegree_le_liminf h hg).trans_eq Dg.liminf_eq
  have fin : g.HasFiniteCurveDegree := ne_top_of_le_ne_top ENNReal.ofReal_ne_top lsc
  have dg_le : g.dg ≤ ∑ v ∈ N, CurveFiltration.con v (y v) g - ip g g :=
    ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' dg fun n => ENNReal.toReal_nonneg) lsc
  refine ⟨fin, le, le_antisymm ((le g fin).trans_eq (coneInner_self g)) ?_⟩
  rw [CurveFiltration.Deg, ← coneInner_self]
  linarith

omit [Infinite K] in
theorem up_succ (f : ℕ) (s : OnePoint K) : Λ.up (f + 1) s = Λ.up f (Λ.up 1 s) := by
  cases s <;> rfl

omit [Infinite K] in
theorem up_zero (s : OnePoint K) : Λ.up 0 s = s := by
  cases s <;> rfl

omit [Infinite K] in
theorem Q_succ (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Lev.Q, pow_succ']

omit [Infinite K] in
theorem root_injective (f : ℕ) : Function.Injective (Λ.root f) := Function.LeftInverse.injective (Λ.up_root f)

theorem frob_iter_fib (f : ℕ) (ξ : CurveFiltration Λ M) (s : OnePoint K) : (CurveFiltration.frob^[f] ξ).fib s = ξ.fib (Λ.up f s) := by
  induction f generalizing s with
  | zero => rw [up_zero, Function.iterate_zero_apply]
  | succ f ih => rw [Function.iterate_succ_apply', CurveFiltration.frob_fib, ih, up_succ f]

theorem frob_iter_spec (f : ℕ) (ξ η : CurveFiltration Λ M) (s : OnePoint K) (x : M.F) :
    ip (CurveFiltration.frob^[f] ξ) (CurveFiltration.frob^[f] η) = ip ξ η ∧ (CurveFiltration.frob^[f] ξ).IntegratedDegree = Λ.Q f * ξ.IntegratedDegree ∧
      CurveFiltration.con s (Λ.Q f • x) (CurveFiltration.frob^[f] ξ) = Λ.Q f * CurveFiltration.con (Λ.up f s) x ξ := by
  induction f generalizing s with
  | zero => simp [Lev.Q, up_zero]
  | succ f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := CurveFiltration.frob_spec (CurveFiltration.frob^[f] ξ) (CurveFiltration.frob^[f] η) s (Λ.Q f • x)
    obtain ⟨k₁, k₂, k₃⟩ := ih (Λ.up 1 s)
    simp only [Function.iterate_succ_apply', Q_succ, mul_smul, up_succ f]
    rw [h₁, h₂, h₃, k₁, k₂, k₃]
    push_cast
    exact ⟨rfl, (mul_assoc ..).symm, (mul_assoc ..).symm⟩

variable [DecidableEq (OnePoint K)]

theorem Deg_insert {s : OnePoint K} (hs : s ∉ N) {y' : OnePoint K → M.F} (e : ∀ v ∈ N, y' v = y v) (ξ : CurveFiltration Λ M) :
    CurveFiltration.Deg (insert s N) y' ξ = CurveFiltration.con s (y' s) ξ + CurveFiltration.Deg N y ξ := by
  rw [CurveFiltration.Deg, CurveFiltration.Deg, Finset.sum_insert hs, Finset.sum_congr rfl fun v hv => congrArg (CurveFiltration.con v · ξ) (e v hv),
    add_sub_assoc]

theorem Deg_frob_iter (f : ℕ) (N : Finset (OnePoint K)) (y : OnePoint K → M.F) (ξ : CurveFiltration Λ M) :
    CurveFiltration.Deg (N.image (Λ.root f)) (fun v => Λ.Q f • y (Λ.up f v)) (CurveFiltration.frob^[f] ξ) = Λ.Q f * CurveFiltration.Deg N y ξ := by
  have con := fun s x => (frob_iter_spec f ξ ξ s x).2.2
  simp only [CurveFiltration.Deg, CurveFiltration.dg, (frob_iter_spec f ξ ξ OnePoint.infty 0).2.1, con, ENNReal.toReal_mul,
    ENNReal.coe_toReal, Finset.sum_image (root_injective f).injOn, Lev.up_root, mul_sub, Finset.mul_sum]

theorem isHarderNarasimhan_of_frobenius_iterate (f : ℕ) {g : CurveFiltration Λ M}
    (H : CurveFiltration.IsHarderNarasimhan₂ (N.image (Λ.root f)) (fun v => Λ.Q f • y (Λ.up f v)) (Λ.Q f • CurveFiltration.frob^[f] g)) :
    CurveFiltration.IsHarderNarasimhan₂ N y g := by
  have Q : (0 : ℝ) < Λ.Q f := Λ.Q_pos f
  have spec := fun ξ η : CurveFiltration Λ M => frob_iter_spec f ξ η OnePoint.infty 0
  have fin : ∀ ξ : CurveFiltration Λ M, (CurveFiltration.frob^[f] ξ).HasFiniteCurveDegree ↔ ξ.HasFiniteCurveDegree := fun ξ => by
    simp [CurveFiltration.HasFiniteCurveDegree, (spec ξ ξ).2.1, ENNReal.mul_eq_top, (Λ.Q_pos f).ne']
  refine ⟨(fin g).1 ?_, fun ξ hξ => ?_, ?_⟩
  · simpa [← mul_smul, (Λ.Q_pos f).ne'] using H.fin.smul (Λ.Q f)⁻¹
  · have := H.le _ ((fin ξ).2 hξ)
    rw [Deg_frob_iter, coneInner_smul_right, (spec ξ g).1] at this
    exact le_of_mul_le_mul_left this Q
  · have := H.eq
    rw [CurveFiltration.Deg_smul, Deg_frob_iter, ← coneInner_self, coneInner_smul_smul, (spec g g).1, coneInner_self, mul_assoc] at this
    exact mul_left_cancel₀ Q.ne' (mul_left_cancel₀ Q.ne' this)

end StrongCurve
end HarderNarasimhan
end AbcFoundations
