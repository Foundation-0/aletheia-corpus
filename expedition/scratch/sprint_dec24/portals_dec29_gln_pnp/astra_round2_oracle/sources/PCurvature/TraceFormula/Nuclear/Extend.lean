import PCurvature.TraceFormula.Nuclear.Slope
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace PCurvatureTheory.Trace.Nuclear

open Filter Topology Real
open scoped PowerSeries
open PowerSeries (coeff)

variable {K ι : Type*} [NormedField K] {q : Polynomial K} {θ ε δ b : ℝ} {u : Module.End K (ι → K⟦X⟧)}

noncomputable def cut (q : Polynomial K) (n : ℕ) : Module.End K (ι → K⟦X⟧) := (proj q n).compLeft ι

theorem cut_apply (n : ℕ) (f : ι → K⟦X⟧) (i : ι) : cut q n f i = proj q n (f i) := rfl

theorem tendsto_of_decay {a : ℕ → K} (hε : 0 < ε) (C : ℝ) (h : ∀ n, ‖a n‖ ≤ C * exp (-ε * n)) : Tendsto a atTop (𝓝 0) :=
  squeeze_zero_norm h (by simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hε)).const_mul C)

theorem exists_limit (K : Type*) [NormedField K] : ∃ L : (ℕ → K) →ₗ[K] K, ∀ a x, Tendsto a atTop (𝓝 x) → L a = x := by
  let N : Submodule K (ℕ → K) :=
    { carrier := {a | Tendsto a atTop (𝓝 0)}
      add_mem' ha hb := add_zero (0 : K) ▸ Tendsto.add ha hb
      zero_mem' := tendsto_const_nhds
      smul_mem' c _ ha := mul_zero c ▸ Tendsto.const_mul c ha }
  obtain ⟨L, h, h1⟩ := LinearMap.exists_extend_of_notMem (0 : N →ₗ[K] K) (v := 1) (fun h => one_ne_zero (tendsto_const_nhds_iff.1 h)) 1
  refine ⟨L, fun a x ha => ?_⟩
  have : a - x • 1 ∈ N := show Tendsto (fun n => a n - x * 1) _ _ by simpa using ha.sub_const x
  simpa [h1, sub_eq_zero] using LinearMap.congr_fun h ⟨_, this⟩

theorem within_of_tendsto {F : ℕ → K⟦X⟧} {f : K⟦X⟧} (h : ∀ k, Tendsto (fun n => coeff k (F n)) atTop (𝓝 (coeff k f)))
    (hF : ∀ n, Within q ε b (F n)) : Within q ε b f := fun m k hk => by
  refine le_of_tendsto' (x := atTop) (Tendsto.norm ?_) fun n => hF n m k hk
  simp only [PowerSeries.coeff_mul]
  exact tendsto_finsetSum _ fun i _ => (h _).const_mul _

variable [IsUltrametricDist K]

theorem within_sub_proj (hq : Unital q) {f : K⟦X⟧} (h : Within q ε b f) (hδ : 0 ≤ δ) (hε : δ ≤ ε) (n : ℕ) :
    Within q δ (b * exp (-(ε - δ) * n)) (f - proj q n f) := hq.within_iff_proj.2 fun m => by
  refine ((hq.within_iff_proj.1 h (max m n)).congr ?_).mono ?_
  · rcases le_total m n with h | h <;> simp [hq.proj_proj, h]
  · rw [mul_assoc, ← exp_add, Nat.cast_max]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [le_max_left (m : ℝ) n, le_max_right (m : ℝ) n])) h.nonneg

theorem Slope.sub {v} (hu : Slope q θ u) (hv : Slope q θ v) : Slope q θ (u - v) := by
  refine ⟨hu.pos, ?_⟩
  filter_upwards [hu.le, hv.le] with ε ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨max C D, fun b f h i => ?_⟩
  have := (h i).nonneg
  exact ((hC b f h i).mono le_rfl (by gcongr; simp)).sub ((hD b f h i).mono le_rfl (by gcongr; simp))

theorem Slope.mem_poles [Fintype ι] (hu : Slope q θ u) (hq : Unital q) {f} (hf : f ∈ rows q ι) {c : ℕ} {i : ι}
    (h : ∀ n, u (cut q n f) i ∈ poles q c) : u f i ∈ poles q c := fun k hk => by
  obtain ⟨ε, hε, ⟨C, hC⟩, b, hb⟩ :=
    (positive.and (hu.le.and (rescale hu.pos (rescale two_pos (eventually_within (Trace.mem_rows.1 hf)))))).exists
  have pos := mul_pos hu.pos hε
  refine tendsto_const_nhds_iff.1 (tendsto_of_decay pos (C * b) fun n => ?_)
  have := (hq.bd_pow c).unit_mul (hC _ (f - cut q n f) (fun i => within_sub_proj hq (hb i) pos.le (by linarith) n) i).bd k
  rwa [map_sub, Pi.sub_apply, mul_sub, map_sub, h n k hk, sub_zero, two_mul, add_sub_cancel_right, ← mul_assoc] at this

theorem exists_extension [CompleteSpace K] (hq : Unital q) (hu : Banded q u) : ∃ H : Module.End K (ι → K⟦X⟧),
    (∀ n f, (∀ i, f i ∈ poles q n) → H f = u f) ∧ ∀ θ > 1, Slope q θ H := by
  obtain ⟨L, hL⟩ := exists_limit K
  obtain ⟨H, hH⟩ : ∃ H : Module.End K (ι → K⟦X⟧), ∀ f i k, coeff k (H f i) = L fun n => coeff k (u (cut q n f) i) := by
    refine ⟨⟨⟨fun f i => .mk fun k => L fun n => coeff k (u (cut q n f) i), fun f g => ?_⟩, fun c f => ?_⟩, by simp⟩
    · ext i k; simp only [map_add, Pi.add_apply, PowerSeries.coeff_mk]; exact L.map_add _ _
    · ext i k; simp only [map_smul, Pi.smul_apply, PowerSeries.coeff_mk]; exact L.map_smul c _
  refine ⟨H, fun n f hf => ?_, fun θ hθ => ⟨one_pos.trans hθ, positive.mono fun ε hε => ?_⟩⟩
  · ext i k
    refine (hH ..).trans (hL _ _ (tendsto_atTop_of_eventually_const (i₀ := n) fun m hm => ?_))
    rw [show cut q m f = f from funext fun i => hq.proj_eq_self (poles_mono q hm (hf i))]
  obtain ⟨c, hc⟩ := hu.1
  obtain ⟨C, hC⟩ := hu.2 ((θ - 1) * ε) (mul_pos (sub_pos.2 hθ) hε)
  refine ⟨C * exp ((θ + c) * ε), fun b f hf i => ?_⟩
  have hb := (hf i).nonneg
  have mem (n i) : (cut q (n + 1) f - cut q n f) i ∈ poles q (n + 1) :=
    sub_mem (hq.proj_mem _ _) (poles_mono q n.le_succ (hq.proj_mem _ _))
  have bd (n : ℕ) : Bd (C * exp ((θ - 1) * ε) * b * exp (-ε) ^ n) (u (cut q (n + 1) f - cut q n f) i) := by
    refine Bd.mono (hC _ _ (mem n) (b * exp (-(θ * ε) * n)) (by positivity) (fun i => ?_) i) (le_of_eq ?_)
    · exact (hq.bd_proj (hq.within_iff_proj.1 (hf i) n) (n + 1)).congr (by simp [hq.proj_proj, cut_apply])
    · trans C * b * (exp ((θ - 1) * ε * (n + 1 : ℕ)) * exp (-(θ * ε) * n))
      · ring
      rw [mul_right_comm C (exp _), mul_assoc (C * b), ← exp_nat_mul, ← exp_add, ← exp_add]
      congr 2; push_cast; ring
  have step (n : ℕ) : Within q ε (C * exp ((θ + c) * ε) * b) (u (cut q (n + 1) f - cut q n f) i) := by
    refine (within_of_mem_poles hq hε.le (hc _ _ (mem n) i) (bd n)).mono le_rfl (le_of_eq ?_)
    rw [show (θ + c) * ε = ε * (n + 1 + c : ℕ) + (θ - 1) * ε + n * -ε by push_cast; ring, exp_add, exp_add, exp_nat_mul]
    ring
  refine within_of_tendsto (F := fun n => u (cut q n f) i) (fun k => ?_) fun n => ?_
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun n => coeff k (u (cut q n f) i)) (exp (-ε))
      (C * exp ((θ - 1) * ε) * b) (by simpa) fun n => by simpa [dist_eq_norm'] using bd n k)
    rwa [hH, hL _ _ hx]
  · induction n with
    | zero => simpa [show cut q 0 f = 0 from funext fun i => proj_eq_zero (by simp)] using within_zero (q := q) (ε := ε) (step 0).nonneg
    | succ n ih => simpa using ih.add (step n)

end PCurvatureTheory.Trace.Nuclear
