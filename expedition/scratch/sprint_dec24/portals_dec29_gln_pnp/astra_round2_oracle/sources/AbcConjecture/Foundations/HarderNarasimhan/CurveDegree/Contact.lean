module

public import AbcConjecture.Foundations.HarderNarasimhan.CurveDegree.Degree
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace CurveDegree
open ValLat Cv HCone
variable {K : Type} [Field K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

theorem exists_mcShane {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (tri : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hv : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [hv j i, tri (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [hv j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, tri x y (g i)]

theorem sqrt_d1_triangle {L : Type*} [Lattice L] [ValLat L] (x y w : L) : √(d1 x w) ≤ √(d1 x y) + √(d1 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (d1_triangle x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (d1_nonneg x y), Real.sq_sqrt (d1_nonneg y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (d1 x y))) (Real.sqrt_nonneg (d1 y w))]

variable [Infinite K]

theorem conAt_sub_le {f g : ℕ} {𝔞 𝔟 : Subbundle₂ M} (ha : 𝔞.FinDeg) (hb : 𝔟.FinDeg) (s : OnePoint K) (z : M.F) :
    𝔞.conAt Λ f s z - 𝔟.conAt Λ g s z ≤ nrm z * √(d1 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨𝔞', ha', ea, -, ca⟩ := exists_lift (Λ := Λ) ha (le_max_left f g)
  obtain ⟨𝔟', hb', eb, -, cb⟩ := exists_lift (Λ := Λ) hb (le_max_right f g)
  rw [← ea, ← eb, ← ca, ← cb, d1_eq_add_sub, ← gen_inf, val_gen, val_gen, val_gen, Subbundle₂.conAt, Subbundle₂.conAt, ← sub_div,
    div_le_iff₀' (coe_Q_pos Λ _), ← mul_assoc, ← nrm_smul]
  exact Subbundle₂.con_sub_le (det_ne_zero _) _ _ ha' hb' _

def IsCon (s : OnePoint K) (z : M.F) (c : Cv Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.conAt Λ f s z) ∧ ∀ x y, c x - c y ≤ nrm z * √(d1 x y)

theorem exists_isCon (s : OnePoint K) (z : M.F) : ∃ c : Cv Λ M → ℝ, IsCon s z c := by
  have : Nonempty (ℕ × {𝔟 : Subbundle₂ M // 𝔟.FinDeg}) := ⟨0, _, (Subbundle₂.const_finDeg ⊥).1⟩
  obtain ⟨c, ext, lip⟩ := exists_mcShane (ρ := fun x y : Cv Λ M => nrm z * √(d1 x y))
    (fun x => by rw [d1_self, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_d1_triangle x y w) (nrm_nonneg z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : Subbundle₂ M // 𝔟.FinDeg} => gen Λ i.1 i.2.1 i.2.2) (v := fun i => i.2.1.conAt Λ i.1 s z)
    fun i j => conAt_sub_le i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), lip⟩

theorem tendsto_of_sqrt_lip {L : Type*} [Lattice L] [ValLat L] {c : L → ℝ} {C : ℝ}
    (lip : ∀ x y, c x - c y ≤ C * √(d1 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => d1 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨d1_comm x (u n) ▸ lip _ _, lip _ _⟩

theorem tendsto_val {L : Type*} [Lattice L] [ValLat L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => d1 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (abs_val_sub_le _ _).trans_eq (d1_comm _ x)) h)

theorem exists_seq_le {x y : Cv Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → Subbundle₂ M) (ha : ∀ n, (𝔞 n).FinDeg)
    (hb : ∀ n, (𝔟 n).FinDeg), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => d1 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => d1 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb nx ny using fun n : ℕ => exists_gen_pair x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).inf (𝔟 n), ha, fun n => (ha n).inf (hb n), fun n => Subbundle₂.le_def.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => d1_nonneg _ _) nx lim,
    squeeze_zero (fun _ => d1_nonneg _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (near_join_inf (nx n) (ny n)).2

theorem exists_seq (x : Cv Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → Subbundle₂ M) (ha : ∀ n, (𝔞 n).FinDeg),
    Tendsto (fun n => d1 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_seq_le (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : Subbundle₂ M) (f : ℕ) (s : OnePoint K)

theorem conAt_level_zero (z : M.F) : 𝔟.conAt Λ 0 s z = 𝔟.con (nodeMat s) z := by
  simp [Subbundle₂.conAt, Lev.Q]

theorem conAt_one (z : M.F) : 𝔟.conAt (Lev.one K) f s z = 𝔟.con (nodeMat s) z := by
  simp [Subbundle₂.conAt]

theorem conAt_zero : 𝔟.conAt Λ f s 0 = 0 := by
  rw [Subbundle₂.conAt, HCone.smul_zero, Subbundle₂.con_zero (det_ne_zero _), zero_div]

theorem conAt_addConst (z : M.F) (a : ℝ) : 𝔟.conAt Λ f s (z.addConst a) = 𝔟.conAt Λ f s z + a * 𝔟.rk := by
  have hQ := (coe_Q_pos Λ f).ne'
  have e : Λ.Q f • z.addConst a = (Λ.Q f • z).addConst (Λ.Q f * a) := Fil.ext (funext fun b => by
    rw [Fil.addConst_step, Fil.smul_step (Λ.Q_pos f).ne', Fil.smul_step (Λ.Q_pos f).ne', Fil.addConst_step, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [Subbundle₂.conAt, Subbundle₂.conAt, e, Subbundle₂.con_addConst (det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem conAt_incr_mono {𝔟' : Subbundle₂ M} (h : 𝔟' ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.conAt Λ f s z - 𝔟'.conAt Λ f s z ≤ 𝔟.conAt Λ f s z' - 𝔟'.conAt Λ f s z' := by
  simp only [Subbundle₂.conAt, ← sub_div]
  refine div_le_div_of_nonneg_right (Subbundle₂.con_incr_mono (det_ne_zero _) _ _ h fun a => ?_) (coe_Q_pos Λ f).le
  rw [Fil.smul_step (Λ.Q_pos f).ne', Fil.smul_step (Λ.Q_pos f).ne']
  exact hz _

theorem fib_zeroPt : 𝔟.fib (zeroPt (nodeMat s)) = 𝔟.fib (pt s) := by
  rcases zeroPt_nodeMat s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, Subbundle₂.fib_smul _ _ (neg_ne_zero.2 one_ne_zero)]

theorem conAt_width {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.conAt (Lev.one K) f s z = ip (Fil.ind (𝔟.at (Lev.one K) f s)) z := by
  rw [conAt_one, Subbundle₂.con_width (det_ne_zero _) _ h₀ h₁, fib_zeroPt, Subbundle₂.at, Lev.one_root]
end Level

namespace IsCon
variable {s : OnePoint K} {z z' : M.F} {c c' : Cv Λ M → ℝ}

theorem tendsto (h : IsCon s z c) {x : Cv Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → Subbundle₂ M} {ha : ∀ n, (𝔞 n).FinDeg}
    (lim : Tendsto (fun n => d1 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).conAt Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendsto_of_sqrt_lip h.2 lim

theorem cst (h : IsCon s z c) (S : M.Sub Unit) : c (cst Λ S) = ip (Fil.ind S) z := by
  rw [cst_eq_gen, h.1, conAt_level_zero, Subbundle₂.con_const (det_ne_zero _)]

theorem zero (h : IsCon s 0 c) (x : Cv Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_seq x
  exact tendsto_nhds_unique (by simpa only [conAt_zero] using h.tendsto lim) tendsto_const_nhds

theorem addConst {a : ℝ} (h : IsCon s z c) (h' : IsCon s (z.addConst a) c') (x : Cv Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_seq x
  refine tendsto_nhds_unique (h'.tendsto lim) ?_
  simpa only [conAt_addConst, val_gen] using (h.tendsto lim).add ((tendsto_val lim).const_mul a)

theorem incr_mono (h : IsCon s z c) (h' : IsCon s z' c') {x y : Cv Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := exists_seq_le hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto lx).sub (h.tendsto ly)) ((h'.tendsto lx).sub (h'.tendsto ly))
    fun n => conAt_incr_mono _ _ _ (le n) hz

theorem width {c : Cv (Lev.one K) M → ℝ} (h : IsCon s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : Cv (Lev.one K) M) : c x = ip (Fil.ind (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_seq x
  have lip : ∀ S T : M.Sub Unit, ip (Fil.ind S) z - ip (Fil.ind T) z ≤ nrm z * √(d1 S T) := fun S T => by
    rw [coneInner_comm _ z, coneInner_comm _ z, ← Fil.dist_ind_sq, Real.sqrt_sq dist_nonneg]
    exact product_sub_product_le ..
  have fib : Tendsto (fun n => d1 (x.1 s) ((𝔞 n).at (Lev.one K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => d1_nonneg _ _) (fun n => (d1_le_iff x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendsto lim) ?_
  simpa only [conAt_width _ _ _ h₀ h₁] using tendsto_of_sqrt_lip (c := fun S => ip (Fil.ind S) z) lip fib
end IsCon

end CurveDegree
end HarderNarasimhan
end AbcFoundations
