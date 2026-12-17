/- Reading edition
Extends normalized pairing evaluations from generators to all approximable families
through a Lipschitz extension lemma with square-root distance control, then proves
continuity, translation, monotonicity and vanishing properties of such extensions.
-/

module
public import P.Auxiliary.A.ApproximationDegreeOfFamilies
import P.Auxiliary.V.ValuedLatticeDistanceBasics
import P.Auxiliary.G.GramPairingLayerCakeFormula

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace LatticeApproximation2
open ValuedLattice ApproximableFamily MetricCone
variable {K : Type} [Field K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem exists_extension_of_sub_le_dist {X I : Type*} [Nonempty I] {ρ : X → X → ℝ} (self : ∀ x, ρ x x = 0)
    (degree_blockSum_ge : ∀ x y w, ρ x w ≤ ρ x y + ρ y w) {g : I → X} {v : I → ℝ} (hWitness : ∀ i j, v i - v j ≤ ρ (g i) (g j)) :
    ∃ c : X → ℝ, (∀ i, c (g i) = v i) ∧ ∀ x y, c x - c y ≤ ρ x y := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have bdd : ∀ x, BddBelow (Set.range fun i => v i + ρ x (g i)) := fun x =>
    ⟨v i₀ - ρ (g i₀) x, Set.forall_mem_range.2 fun i => by linarith [hWitness i₀ i, degree_blockSum_ge (g i₀) x (g i)]⟩
  refine ⟨fun x => ⨅ i, v i + ρ x (g i), fun j => le_antisymm ?_ ?_, fun x y => ?_⟩
  · simpa [self] using ciInf_le (bdd (g j)) j
  · exact le_ciInf fun i => by linarith [hWitness j i]
  · exact sub_le_comm.1 (le_ciInf fun i => by linarith [ciInf_le (bdd x) i, degree_blockSum_ge x y (g i)])

theorem sqrt_dist_triangle {L : Type*} [Lattice L] [ValuedLattice L] (x y w : L) : √(dist2 x w) ≤ √(dist2 x y) + √(dist2 y w) := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [valDist_triangle x y w, Real.sq_sqrt (valDist_nonneg x y), Real.sq_sqrt (valDist_nonneg y w),
    Real.sqrt_nonneg (dist2 x y), Real.sqrt_nonneg (dist2 y w)]

variable [Infinite K]

theorem pairing_sub_le_norm_mul_sqrt_dist {f g : ℕ} {𝔞 𝔟 : SaturatedFamily M} (ha : 𝔞.HasFiniteDegree) (hb : 𝔟.HasFiniteDegree) (s : OnePoint K) (z : M.F) :
    𝔞.normalizedEvalAt Λ f s z - 𝔟.normalizedEvalAt Λ g s z ≤ norm2 z * √(dist2 (gen Λ f 𝔞 ha) (gen Λ g 𝔟 hb)) := by
  obtain ⟨aNext, ha', e₁, -, c₁⟩ := nonempty_lift_int (Λ := Λ) ha (le_max_left f g)
  obtain ⟨otherFamily4, hb', e₂, -, c₂⟩ := nonempty_lift_int (Λ := Λ) hb (le_max_right f g)
  have key := SaturatedFamily.extension_sub_le (chartMatrix_det_ne_zero (Λ.onePointInverseIterate (max f g) s)) aNext otherFamily4 ha' hb' (Λ.Q (max f g) • z)
  rw [normOf_smul] at key
  rw [← c₁, ← c₂, ← e₁, ← e₂, dist_eq_val_sub_two_inf, val_gen, val_gen, ← gen_inf, val_gen, SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt,
    ← sub_div, div_le_iff₀ (coe_Q_pos Λ _)]
  linarith

def IsPairingExtension (s : OnePoint K) (z : M.F) (c : ApproximableFamily Λ M → ℝ) : Prop :=
  (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.normalizedEvalAt Λ f s z) ∧ ∀ x y, c x - c y ≤ norm2 z * √(dist2 x y)

theorem exists_pairing_extension (s : OnePoint K) (z : M.F) : ∃ c : ApproximableFamily Λ M → ℝ, IsPairingExtension s z c := by
  obtain ⟨c, hc, distBound2⟩ := @exists_extension_of_sub_le_dist _ (Σ _ : ℕ, {𝔟 : SaturatedFamily M // 𝔟.HasFiniteDegree}) ⟨⟨0, _, (SaturatedFamily.const_finiteDegree_and_degree_zero ⊤).1⟩⟩
    (fun x y : ApproximableFamily Λ M => norm2 z * √(dist2 x y)) (fun x => by simp [valDist_self])
    (fun x y w => by simpa only [← mul_add] using mul_le_mul_of_nonneg_left (sqrt_dist_triangle x y w) (normOf_nonneg z))
    (fun i => gen Λ i.1 i.2.1 i.2.2) (fun i => i.2.1.normalizedEvalAt Λ i.1 s z) fun i j => pairing_sub_le_norm_mul_sqrt_dist i.2.2 j.2.2 s z
  exact ⟨c, fun f 𝔟 h => hc ⟨f, 𝔟, h⟩, distBound2⟩

theorem tendsto_of_sub_le_mul_sqrt_dist {L : Type*} [Lattice L] [ValuedLattice L] {c : L → ℝ} {C : ℝ}
    (distBound2 : ∀ x y, c x - c y ≤ C * √(dist2 x y)) {u : ℕ → L} {x : L} (h : Tendsto (fun n => dist2 x (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => c (u n)) atTop (𝓝 (c x)) := by
  have h0 : Tendsto (fun n => |C| * √(dist2 x (u n))) atTop (𝓝 0) := by simpa using h.sqrt.const_mul |C|
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h0)
  have hC := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg (dist2 x (u n)))
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨(distBound2 _ _).trans (by rwa [valDist_comm]), (distBound2 _ _).trans hC⟩

theorem tendsto_val_of_dist_tendsto_zero {L : Type*} [Lattice L] [ValuedLattice L] {u : ℕ → L} {x : L}
    (h : Tendsto (fun n => dist2 x (u n)) atTop (𝓝 0)) : Tendsto (fun n => val (u n)) atTop (𝓝 (val x)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) h)
  rw [Real.dist_eq, valDist_comm]
  exact abs_val_sub_le_valDist _ _

theorem exists_gen_approx_of_le {x y : ApproximableFamily Λ M} (h : y ≤ x) : ∃ (f : ℕ → ℕ) (𝔞 𝔟 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree)
    (hb : ∀ n, (𝔟 n).HasFiniteDegree), (∀ n, 𝔟 n ≤ 𝔞 n) ∧ Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) ∧
      Tendsto (fun n => dist2 y (gen Λ (f n) (𝔟 n) (hb n))) atTop (𝓝 0) := by
  choose f 𝔞 𝔟 ha hb hx hy using fun n : ℕ => exists_gen_approx_pair (Λ := Λ) x y (Nat.one_div_pos_of_nat (n := n))
  have lim : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
  refine ⟨f, fun n => (𝔞 n).join2 (𝔟 n), fun n => (𝔟 n).inf2 (𝔞 n), fun n => (ha n).join2 (hb n),
    fun n => (hb n).inf2 (ha n), fun n => (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right).trans SaturatedFamily.le_join_left2,
    squeeze_zero (fun n => valDist_nonneg _ _) (fun n => ?_) lim, squeeze_zero (fun n => valDist_nonneg _ _) (fun n => ?_) lim⟩
  · rw [gen_sup _ (ha n) (hb n), ← sup_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_left (dist_sup_inf_le_add ..) (valDist_nonneg ..)).trans (by linarith [hx n, hy n])
  · rw [gen_inf _ (hb n) (ha n), ← inf_eq_left.2 h]
    exact (le_of_add_le_of_nonneg_right (dist_sup_inf_le_add ..) (valDist_nonneg ..)).trans (by linarith [hx n, hy n])

theorem exists_gen_approx (x : ApproximableFamily Λ M) : ∃ (f : ℕ → ℕ) (𝔞 : ℕ → SaturatedFamily M) (ha : ∀ n, (𝔞 n).HasFiniteDegree),
    Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0) := by
  obtain ⟨f, 𝔞, -, ha, -, -, lim, -⟩ := exists_gen_approx_of_le (le_refl x)
  exact ⟨f, 𝔞, ha, lim⟩

section Level
omit [Infinite K]
variable (𝔟 : SaturatedFamily M) (f : ℕ) (s : OnePoint K)

theorem pairing_level_zero (z : M.F) : 𝔟.normalizedEvalAt Λ 0 s z = 𝔟.localPairing (chartMatrix s) z := by simp [SaturatedFamily.normalizedEvalAt, FrobeniusData.Q]

theorem pairing_trivial_lattice (z : M.F) : 𝔟.normalizedEvalAt (FrobeniusData.one2 K) f s z = 𝔟.localPairing (chartMatrix s) z := by simp [SaturatedFamily.normalizedEvalAt]

theorem pairing_zero : 𝔟.normalizedEvalAt Λ f s 0 = 0 := by
  rw [SaturatedFamily.normalizedEvalAt, MetricCone.smul_zero2, SaturatedFamily.extension_zero (chartMatrix_det_ne_zero _), zero_div]

theorem pairing_shift (z : M.F) (a : ℝ) : 𝔟.normalizedEvalAt Λ f s (z.translate2 a) = 𝔟.normalizedEvalAt Λ f s z + a * 𝔟.growthRate := by
  have hQ : (Λ.Q f : ℝ) ≠ 0 := (coe_Q_pos Λ f).ne'
  have e : Λ.Q f • z.translate2 a = (Λ.Q f • z).translate2 ((Λ.Q f : ℝ) * a) := by
    ext b
    rw [Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne', Filtration2.step_translate, Filtration2.step_translate, Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne']
    field_simp
  rw [SaturatedFamily.normalizedEvalAt, SaturatedFamily.normalizedEvalAt, e, SaturatedFamily.extension_shift (chartMatrix_det_ne_zero _), add_div, mul_assoc, mul_div_cancel_left₀ _ hQ]

theorem pairing_sub_mono {otherFamily4 : SaturatedFamily M} (h : otherFamily4 ≤ 𝔟) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    𝔟.normalizedEvalAt Λ f s z - otherFamily4.normalizedEvalAt Λ f s z ≤ 𝔟.normalizedEvalAt Λ f s z' - otherFamily4.normalizedEvalAt Λ f s z' := by
  simp only [SaturatedFamily.normalizedEvalAt, div_sub_div_same]
  refine div_le_div_of_nonneg_right (SaturatedFamily.extension_sub_mono (chartMatrix_det_ne_zero _) 𝔟 otherFamily4 h fun a => ?_) (coe_Q_pos Λ f).le
  simpa only [Filtration2.smul_step_of_ne_zero (Λ.qpow_pos f).ne'] using hz _

theorem eval_neg_point_eq_eval_point : 𝔟.eval2 (kernelVector (chartMatrix s)) = 𝔟.eval2 (point2 s) := by
  induction s using OnePoint.rec with
  | infty => simpa [kernelVector, chartMatrix, point2] using SaturatedFamily.eval_smul_of_ne_zero (𝔟 := 𝔟) (c := -1) (point2 OnePoint.infty) (by simp)
  | coe a => simp [kernelVector, chartMatrix, point2]

theorem pairing_eq_inner_of_bounded {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.normalizedEvalAt (FrobeniusData.one2 K) f s z = pairing2 (Filtration2.indicator2 (𝔟.at (FrobeniusData.one2 K) f s)) z := by
  rw [pairing_trivial_lattice, SaturatedFamily.extension_of_step_window (chartMatrix_det_ne_zero s) 𝔟 h₀ h₁, eval_neg_point_eq_eval_point, SaturatedFamily.at, FrobeniusData.one_down]
end Level

namespace IsPairingExtension
variable {s : OnePoint K} {z z' : M.F} {c c' : ApproximableFamily Λ M → ℝ}

theorem tendsto_pairing (h : IsPairingExtension s z c) {x : ApproximableFamily Λ M} {f : ℕ → ℕ} {𝔞 : ℕ → SaturatedFamily M} {ha : ∀ n, (𝔞 n).HasFiniteDegree}
    (lim : Tendsto (fun n => dist2 x (gen Λ (f n) (𝔞 n) (ha n))) atTop (𝓝 0)) :
    Tendsto (fun n => (𝔞 n).normalizedEvalAt Λ (f n) s z) atTop (𝓝 (c x)) :=
  (tendsto_of_sub_le_mul_sqrt_dist h.2 lim).congr fun _ => h.1 _ _ _

theorem constantLift (h : IsPairingExtension s z c) (S : M.Sub Unit) : c (constantLift Λ S) = pairing2 (Filtration2.indicator2 S) z := by
  rw [eq_gen_const, h.1, pairing_level_zero, SaturatedFamily.localPairing_const (chartMatrix_det_ne_zero s)]

theorem topPath (h : IsPairingExtension s 0 c) (x : ApproximableFamily Λ M) : c x = 0 := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  exact tendsto_nhds_unique (by simpa only [pairing_zero] using h.tendsto_pairing lim) tendsto_const_nhds

theorem translate2 {a : ℝ} (h : IsPairingExtension s z c) (h' : IsPairingExtension s (z.translate2 a) c') (x : ApproximableFamily Λ M) :
    c' x = c x + a * val x := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  exact tendsto_nhds_unique (by simpa only [pairing_shift] using h'.tendsto_pairing lim)
    (by simpa only [val_gen] using (h.tendsto_pairing lim).add ((tendsto_val_of_dist_tendsto_zero lim).const_mul a))

theorem sub_le_sub_of_step_le (h : IsPairingExtension s z c) (h' : IsPairingExtension s z' c') {x y : ApproximableFamily Λ M} (hxy : y ≤ x)
    (hz : ∀ a, z.step a ≤ z'.step a) : c x - c y ≤ c' x - c' y := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb, hle, la, lb⟩ := exists_gen_approx_of_le hxy
  exact le_of_tendsto_of_tendsto' ((h.tendsto_pairing la).sub (h.tendsto_pairing lb)) ((h'.tendsto_pairing la).sub (h'.tendsto_pairing lb))
    fun n => pairing_sub_mono (𝔞 n) (f n) s (hle n) hz

theorem eq_inner_of_bounded {c : ApproximableFamily (FrobeniusData.one2 K) M → ℝ} (h : IsPairingExtension s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : ApproximableFamily (FrobeniusData.one2 K) M) : c x = pairing2 (Filtration2.indicator2 (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := exists_gen_approx x
  have distBound2 : ∀ u v : ApproximableFamily (FrobeniusData.one2 K) M,
      pairing2 (Filtration2.indicator2 (u.1 s)) z - pairing2 (Filtration2.indicator2 (v.1 s)) z ≤ norm2 z * √(dist2 u v) := fun u v => by
    rw [inner_comm _ z, inner_comm _ z]
    refine (le_abs_self _).trans ((abs_inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (normOf_nonneg z)))
    rw [← Real.sqrt_sq dist_nonneg, Filtration2.dist_indicator_sq]
    exact Real.sqrt_le_sqrt ((ApproximableFamily.dist_le_iff_forall u v _).1 le_rfl s)
  have t : Tendsto (fun n => pairing2 (Filtration2.indicator2 ((gen (FrobeniusData.one2 K) (f n) (𝔞 n) (ha n)).1 s)) z) atTop (𝓝 (c x)) :=
    (h.tendsto_pairing lim).congr fun n => pairing_eq_inner_of_bounded (𝔞 n) (f n) s h₀ h₁
  exact tendsto_nhds_unique t (tendsto_of_sub_le_mul_sqrt_dist distBound2 lim)
end IsPairingExtension

end LatticeApproximation2
end LocalModels
end AuxiliaryTheory
