/- Reading edition
Over infinite K, extends normalizedEvalAt to ApproximableFamily Λ M with modulus
norm2 z * √dist2 via a McShane infimum, then passes to generator limits to prove
constant, zero, shift, monotonicity, and FrobeniusData.one2 step-window laws.
-/

module

public import P.Auxiliary.A.ApproximableFamilyDegreeInequalities
import P.Auxiliary.V.ValuedLatticeDistanceLemmas
import P.Auxiliary.F.FiltrationInnerProductLayerCake

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LipschitzPairing
open ValuedLattice ApproximableFamily MetricCone
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem exists_extension_of_sub_le_dist {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (hTriangle : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hWitness : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x => by
    obtain ⟨j⟩ := ‹Nonempty I›
    exact ⟨v j - ρ (g j) x, Set.forall_mem_range.2 fun i => by linarith [hWitness j i, hTriangle (g j) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ (le_ciInf fun i => by linarith [hWitness j i]),
    fun x y => sub_le_comm.1 (le_ciInf fun i => ?_)⟩
  · exact (ciInf_le (bdd _) j).trans_eq (by rw [self, add_zero])
  · linarith [ciInf_le (bdd x) i, hTriangle x y (g i)]

theorem sqrt_dist_triangle {L : Type*} [Lattice L] [ValuedLattice L] (x y w : L) : √(dist2 x w) ≤ √(dist2 x y) + √(dist2 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, (valDist_triangle x y w).trans ?_⟩
  rw [add_sq, Real.sq_sqrt (valDist_nonneg x y), Real.sq_sqrt (valDist_nonneg y w)]
  linarith [mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg (dist2 x y))) (Real.sqrt_nonneg (dist2 y w))]

variable [Infinite K]

theorem pairing_sub_le_norm_mul_sqrt_dist {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb :
    𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.normalizedEvalAt Λ f s z - 𝔟.normalizedEvalAt Λ g s z ≤ norm2 z * √(dist2 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨liftedA, ha', hLiftA, -, hLiftAProperty⟩ := exists_stage_lift (Λ := Λ) ha (le_max_left f g)
  obtain ⟨otherFamily2, hb', hLiftB, -, hLiftBProperty⟩ := exists_stage_lift (Λ := Λ) hb (le_max_right f g)
  rw [← hLiftA, ← hLiftB, ← hLiftAProperty, ← hLiftBProperty, dist_eq_val_sub_two_inf, ← gen_inf, val_gen,
      val_gen, val_gen, SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, ← sub_div,
    div_le_iff₀' (coe_Q_pos Λ _), ← mul_assoc, ← normOf_smul]
  exact SaturatedFamily.local_pairing_sub_le (chartMatrix_det_ne_zero _) _ _ ha' hb' _

def IsPairingExtension (s : OnePoint K) (z : M.F) (c : ApproximableFamily Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedEvalAt Λ f s z) ∧ ∀ x y, c x - c y ≤ norm2 z * √(dist2 x y)

theorem exists_pairing_extension (s : OnePoint K) (z : M.F) : ∃ c : ApproximableFamily Λ M → ℝ, IsPairingExtension s z c := by
  have : Nonempty (ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) := ⟨0, _, (SaturatedFamily.const_finiteDegree_and_degree_zero ⊥).1⟩
  obtain ⟨c, ext, distBound2⟩ := exists_extension_of_sub_le_dist (ρ := fun x y : ApproximableFamily Λ M => norm2 z * √(dist2 x y))
    (fun x => by rw [valDist_self, Real.sqrt_zero, mul_zero])
    (fun x y w => (mul_le_mul_of_nonneg_left (sqrt_dist_triangle x y w) (normOf_nonneg z)).trans_eq (mul_add ..))
    (g := fun i : ℕ × {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree} => gen Λ i.1 i.2.1 i.2.2) (v := fun i =>
        i.2.1.normalizedEvalAt Λ i.1 s z)
    fun i j => pairing_sub_le_norm_mul_sqrt_dist i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => ext (f, ⟨𝔟, h⟩), distBound2⟩

theorem tendsto_of_sub_le_mul_sqrt_dist {L : Type*} [Lattice L] [ValuedLattice L] {c : L → ℝ} {C : ℝ}
    (distBound2 : ∀ x y, c x - c y ≤ C * √(dist2 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => dist2 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa using h.sqrt.const_mul C))
  exact abs_sub_le_iff.2 ⟨valDist_comm x (u n) ▸ distBound2 _ _, distBound2 _ _⟩

theorem tendsto_val_of_dist_tendsto_zero {L : Type*} [Lattice L] [ValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => dist2 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun _ => (abs_val_sub_le_valDist _ _).trans_eq (valDist_comm _ x)) h)

theorem exists_gen_approx_of_le {x y : ApproximableFamily Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ →
    SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree)
    (hb : ∀ n, (𝔟 n).HasFiniteDegree), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => dist2 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hxDistLe ny using fun n : ℕ => exists_gen_approx_pair x y (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨f, 𝔞, fun n => (𝔞 n).inf2 (𝔟 n), ha, fun n => (ha n).inf2 (hb n), fun n =>
      SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_left,
    squeeze_zero (fun _ => valDist_nonneg _ _) hxDistLe lim,
    squeeze_zero (fun _ => valDist_nonneg _ _) (fun n => ?_) (by simpa using lim.const_mul 2)⟩
  simpa only [inf_eq_right.2 h, one_div] using (dist_sup_inf_gen_le (hxDistLe n) (ny n)).2

theorem exists_gen_approx (x : ApproximableFamily Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree),
    Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_gen_approx_of_le (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K)

theorem pairing_level_zero (z : M.F) : 𝔟.normalizedEvalAt Λ 0 s z = 𝔟.localPairing (chartMatrix s) z := by
  simp [SaturatedFamily.normalizedEvalAt, FrobeniusData.Q]

theorem pairing_trivial_lattice (z : M.F) : 𝔟.normalizedEvalAt (FrobeniusData.one2 K) f s z = 𝔟.localPairing (chartMatrix s) z := by
  simp [SaturatedFamily.normalizedEvalAt]

theorem pairing_zero : 𝔟.normalizedEvalAt Λ f s 0 = 0 := by
  rw [SaturatedFamily.normalizedEvalAt, MetricCone.smul_zero2, SaturatedFamily.extension_zero (chartMatrix_det_ne_zero _), zero_div]

theorem pairing_shift (z : M.F) (a : ℝ) : 𝔟.normalizedEvalAt Λ f s (z.translate2 a) = 𝔟.normalizedEvalAt Λ f s z + a * 𝔟.growthRate := by
  have hQ := (coe_Q_pos Λ f).ne'
  have e : Λ.Q f • z.translate2 a = (Λ.Q f • z).translate2 (Λ.Q f * a) := Filtration2.ext (funext fun b => by
    rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne',
        Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne', Filtration2.step_translate, sub_div,
      mul_div_cancel_left₀ _ hQ])
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, e, SaturatedFamily.extension_shift
      (chartMatrix_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem pairing_sub_mono {otherFamily2 : SaturatedFamily M} (h : otherFamily2 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.normalizedEvalAt Λ f s z - otherFamily2.normalizedEvalAt Λ f s z ≤ 𝔟.normalizedEvalAt Λ f s z' -
        otherFamily2.normalizedEvalAt Λ f s z' := by
  simp only [SaturatedFamily.normalizedEvalAt, ← sub_div]
  refine div_le_div_of_nonneg_right (SaturatedFamily.extension_sub_mono (chartMatrix_det_ne_zero _) _ _ h fun a => ?_) (coe_Q_pos Λ f).le
  rw [Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne', Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne']
  exact hz _

theorem eval_kernelVector_chartMatrix : 𝔟.eval2 (firstRowKernelVector (chartMatrix s)) = 𝔟.eval2 (point2 s) := by
  rcases kernelVector_chartMatrix_eq_or_neg s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SaturatedFamily.eval_smul_of_ne_zero _ _ (neg_ne_zero.2 one_ne_zero)]

theorem pairing_eq_inner_of_bounded {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.normalizedEvalAt (FrobeniusData.one2 K) f s z = pairing2 (Filtration2.indicator2 (𝔟.at (FrobeniusData.one2 K) f s)) z := by
  rw [pairing_trivial_lattice, SaturatedFamily.extension_of_step_window (chartMatrix_det_ne_zero _) _ h₀ h₁,
      eval_kernelVector_chartMatrix, SaturatedFamily.at, FrobeniusData.one_down]
end Level

namespace IsPairingExtension
variable {s : OnePoint K} {z z' : M.F} {c c' : ApproximableFamily Λ M → ℝ}

theorem tendsto_pairing (h : IsPairingExtension s z c) {x : ApproximableFamily Λ M} {f : ℕ → ℕ} {𝔞 : ℕ →
    SaturatedFamily M} {ha : ∀ n, (𝔞 n).HasFiniteDegree}
    (lim : Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).normalizedEvalAt Λ (f n) s z) atTop (𝓝 (c x)) := by
  simpa only [h.1] using tendsto_of_sub_le_mul_sqrt_dist h.2 lim

theorem constantLift (h : IsPairingExtension s z c) (S : M.Sub Unit) : c (constantLift Λ S) = pairing2 (Filtration2.indicator2 S) z := by
  rw [eq_gen_const, h.1, pairing_level_zero, SaturatedFamily.localPairing_const (chartMatrix_det_ne_zero _)]

theorem eval_zero (h : IsPairingExtension s 0 c) (x : ApproximableFamily Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  exact tendsto_nhds_unique (by simpa only [pairing_zero] using h.tendsto_pairing lim) tendsto_const_nhds

theorem translate2 {a : ℝ} (h : IsPairingExtension s z c) (h' : IsPairingExtension s (z.translate2 a) c') (x : ApproximableFamily Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  refine tendsto_nhds_unique (h'.tendsto_pairing lim) ?_
  simpa only [pairing_shift, val_gen] using (h.tendsto_pairing lim).add ((tendsto_val_of_dist_tendsto_zero lim).const_mul a)

theorem sub_le_sub_of_step_le (h : IsPairingExtension s z c) (h' : IsPairingExtension s z' c') {x y :
    ApproximableFamily Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, le, lx, ly⟩ := exists_gen_approx_of_le hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_pairing lx).sub (h.tendsto_pairing ly)) ((h'.tendsto_pairing lx).sub
      (h'.tendsto_pairing ly))
    fun n => pairing_sub_mono _ _ _ (le n) hz

theorem eq_inner_of_bounded {c : ApproximableFamily (FrobeniusData.one2 K) M → ℝ} (h : IsPairingExtension s z c)
    {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : ApproximableFamily (FrobeniusData.one2 K) M) : c x =
        pairing2 (Filtration2.indicator2 (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  have distBound2 : ∀ S T : M.Sub Unit, pairing2 (Filtration2.indicator2 S) z - pairing2 (Filtration2.indicator2 T) z ≤
      norm2 z * √(dist2 S T) := fun S T => by
    rw [inner_comm _ z, inner_comm _ z, ← Filtration2.dist_indicator_sq, Real.sqrt_sq dist_nonneg]
    exact inner_sub_le_norm_mul_dist ..
  have fib : Tendsto (fun n => dist2 (x.1 s) ((𝔞 n).at (FrobeniusData.one2 K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valDist_nonneg _ _) (fun n => (dist_le_iff_forall x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendsto_pairing lim) ?_
  simpa only [pairing_eq_inner_of_bounded _ _ _ h₀ h₁] using tendsto_of_sub_le_mul_sqrt_dist (c := fun S =>
      pairing2 (Filtration2.indicator2 S) z) distBound2 fib
end IsPairingExtension

end LipschitzPairing
end LocalModels
end AuxiliaryTheory
