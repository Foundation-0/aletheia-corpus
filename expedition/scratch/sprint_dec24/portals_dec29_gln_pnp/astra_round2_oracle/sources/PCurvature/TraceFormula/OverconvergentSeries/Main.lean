import PCurvature.TraceFormula.OverconvergentSeries.Frobenius
import PCurvature.TraceFormula.OverconvergentSeries.Evaluation

namespace PCurvatureTheory.Trace
open Polynomial Filter Topology Real
open scoped PowerSeries
variable {K ι : Type*} [NormedField K] [IsUltrametricDist K] {q : K[X]} {Q : ℕ} {ε a b : ℝ} {f g : K⟦X⟧} {α : K}

theorem Stable.pow (h : Stable q Q) {n : ℕ} (hn : 0 < n) : Stable q (Q ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih => exact Series.stable_mul ih h

theorem Within.mul (hq : Unital q) (hε : 0 ≤ ε) (hf : Within q ε a f) (hg : Within q ε b g) : Within q ε (exp ε * a * b) (f * g) := by
  refine hq.within_iff_exists.2 fun n => ⟨∑ k ∈ .range ((q.natDegree + 1) * n),
    coord q k f • (basis q k * proj q (n - (k / (q.natDegree + 1) + 1)) g), sum_mem fun k hk => Submodule.smul_mem _ _ ?_, ?_⟩
  · exact poles_mono q (Nat.add_sub_cancel' (level_lt.2 (Finset.mem_range.1 hk))).le
      (mul_mem_poles (hq.basis_mem (level_lt.1 (Nat.lt_add_one _))) (hq.proj_mem _ g))
  have ha := hf.nonneg
  have hb := hg.nonneg
  have rest : Bd (exp ε * a * b * exp (-ε * n)) ((f - proj q n f) * g) := ((hq.within_iff_proj.1 hf n).mul hg.bd).mono
    ((le_mul_of_one_le_left (by positivity) (one_le_exp hε)).trans_eq (by ring))
  refine (rest.add (Bd.sum (s := .range ((q.natDegree + 1) * n)) rest.nonneg fun k hk =>
    (((hq.bd_basis k).unit_mul (hq.within_iff_proj.1 hg (n - (k / (q.natDegree + 1) + 1)))).smul (coord q k f)).mono ?_)).congr ?_
  · refine (mul_le_mul_of_nonneg_right ((hq.within_iff_coord hε).1 hf k) (by positivity)).trans_eq ?_
    rw [Nat.cast_sub (level_lt.2 (Finset.mem_range.1 hk)), mul_mul_mul_comm, ← exp_add, mul_rotate (exp ε), mul_assoc (a * b), ← exp_add,
      Nat.cast_succ]
    congr 2
    ring
  · simp only [mul_sub, smul_sub, Finset.sum_sub_distrib, sub_mul, hq.proj_eq_sum n f, Finset.sum_mul, smul_mul_assoc, sub_add_sub_cancel]

theorem Within.derivative (hq : Unital q) (hε : 0 ≤ ε) (hf : Within q ε b f) : Within q ε (exp ε * b) (PowerSeries.derivative f) := by
  refine hq.within_iff_exists.2 fun n => ⟨PowerSeries.derivative (proj q (n - 1) f), ?_, ?_⟩
  · cases n
    · simp [hq.proj_eq_sum]
    · exact derivative_mem_poles (hq.proj_mem _ f)
  rw [← map_sub, mul_comm (exp ε), mul_assoc, ← exp_add]
  have : (n : ℝ) ≤ (n - 1 : ℕ) + 1 := mod_cast le_tsub_add
  exact (hq.within_iff_proj.1 hf _).derivative.mono (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) hf.nonneg)

theorem within_of_mem_poles (hq : Unital q) (hε : 0 ≤ ε) {n : ℕ} (hf : f ∈ poles q n) (hb : ∀ k, ‖PowerSeries.coeff k f‖ ≤ b) :
    Within q ε (exp (ε * n) * b) f := fun m k hk => by
  have h0 := Bd.nonneg hb
  rcases le_total n m with h | h
  · rw [poles_mono q h hf k hk, norm_zero]; positivity
  have : (m : ℝ) ≤ n := mod_cast h
  rw [mul_right_comm, ← exp_add]
  exact ((hq.bd_pow m).unit_mul hb k).trans (le_mul_of_one_le_left h0 (one_le_exp (by nlinarith)))

theorem Stable.within_cartier (h : Stable q Q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ C, ∀ a < Q, ∀ b f, Within q ε b f → Within q (Q * ε) (C * b) (cartier Q a f) :=
  (Series.eventually_defect h Q).mono fun _ e => ⟨1, fun _ ha _ _ hf => by simpa using Series.within_cartier e ha hf⟩

theorem over_coe (hq : Unital q) (P : K[X]) : Over q (P : K⟦X⟧) :=
  ⟨1, one_pos, _, within_of_mem_poles hq zero_le_one (coe_mem_poles (Nat.lt_add_one _)) (exists_bd_coeff P).choose_spec⟩
theorem over_inv (hq : Unital q) : Over q (q : K⟦X⟧)⁻¹ := ⟨1, one_pos, _, within_of_mem_poles hq zero_le_one hq.inv_mem_poles hq.bd_inv⟩
theorem Over.add (hf : Over q f) (hg : Over q g) : Over q (f + g) :=
  let ⟨ε, hε, b, hf, hg⟩ := Series.exists_within hf hg
  ⟨ε, hε, b, hf.add hg⟩
theorem Over.mul (hq : Unital q) (hf : Over q f) (hg : Over q g) : Over q (f * g) :=
  let ⟨ε, hε, _, hf, hg⟩ := Series.exists_within hf hg
  ⟨ε, hε, _, hf.mul hq hε.le hg⟩
theorem Over.stretch (h : Stable q Q) (hf : Over q f) : Over q (stretch Q f) := by
  obtain ⟨δ, hδ, b, hf⟩ := hf
  have hQ : (0 : ℝ) < Q := mod_cast h.one_lt.pos
  obtain ⟨ε, e, hε, lt⟩ := ((Series.eventually_defect h Q).and (Ioo_mem_nhdsGT (div_pos hδ hQ))).exists
  exact ⟨ε, hε, _, Series.within_stretch h.toUnital h.one_lt.ne_bot hε.le e (hf.mono ((le_div_iff₀' hQ).1 lt.le) le_rfl)⟩

def Unital.dagger (hq : Unital q) : Subalgebra K K⟦X⟧ where
  carrier := {f | Over q f}
  mul_mem' := Over.mul hq
  add_mem' := Over.add
  algebraMap_mem' c := by simpa using over_coe hq (C c)

theorem mem_rows {h : ι → K⟦X⟧} : h ∈ rows q ι ↔ ∀ i, Over q (h i) := by
  refine ⟨fun m i => ?_, fun m => Submodule.subset_span m⟩
  induction m using Submodule.span_induction with
  | mem h m => exact m i
  | zero => exact ⟨1, one_pos, 0, within_zero le_rfl⟩
  | add _ _ _ _ hf hg => exact hf.add hg
  | smul c _ _ hf => exact let ⟨ε, hε, _, w⟩ := hf; ⟨ε, hε, _, w.smul c⟩

theorem mem_points (hQ : 1 < Q) : α ∈ points q Q ↔ α ^ Q = α ∧ ‖q.eval α‖ = 1 := by
  have : (X ^ Q - X : K[X]) ≠ 0 := fun h => hQ.ne' (by simpa using congrArg natDegree (sub_eq_zero.1 h))
  simp [points, mem_roots this, sub_eq_zero, -mem_roots']

theorem Stable.norm_eval_pow (h : Stable q Q) (hα : ‖α‖ ≤ 1) : ‖q.eval (α ^ Q)‖ = 1 ↔ ‖q.eval α‖ = 1 := by
  obtain ⟨ρ, hρ, d⟩ := Series.exists_defect h
  have d : ‖q.eval α ^ Q - q.eval (α ^ Q)‖ < 1 := by simpa using (d.norm_eval hα).trans_lt hρ
  have key {x y : K} (d : ‖x - y‖ < 1) (hy : ‖y‖ = 1) : ‖x‖ = 1 := by
    simpa [hy, d.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (d.trans_eq hy.symm).ne
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg (q.eval α)) h.one_lt.ne_bot, ← norm_pow]
  exact ⟨key d, key (by rwa [norm_sub_rev])⟩

variable [CompleteSpace K]

theorem value_coe (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (P : K[X]) : value q α (P : K⟦X⟧) = P.eval α := by
  simpa [sub_eq_zero] using Series.norm_value_sub_le (s := 1) (P := P) (b := 0) hq hα hu (over_coe hq P) (by simpa using bd_one) (by simp)
    (by simpa using bd_zero le_rfl)

theorem value_add (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hf : Over q f) (hg : Over q g) :
    value q α (f + g) = value q α f + value q α g :=
  tendsto_nhds_unique (Series.tendsto_value hq hα hu (hf.add hg)) <| by
    simpa [numer, mul_add, add_div] using (Series.tendsto_value hq hα hu hf).add (Series.tendsto_value hq hα hu hg)

theorem value_mul (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hf : Over q f) (hg : Over q g) :
    value q α (f * g) = value q α f * value q α g := by
  have ⟨ε, hε, b, v, w⟩ := Series.exists_within hf hg
  refine Series.value_eq_of_tendsto hq hα hu (hf.mul hq hg) (fun n => q ^ (n + n)) (fun n => numer q n f * numer q n g)
    (fun n => by simpa using hq.bd_pow _) (by simp [hu]) (Series.tendsto_decay hε (b * b)) (fun n => ?_) ?_
  · rw [mul_assoc]
    exact ((((hq.bd_pow n).unit_mul w.bd).mul (within_iff_numer.1 v n)).add ((hq.bd_numer v.bd n).mul (within_iff_numer.1 w n))).congr (by simp; ring)
  · simpa [pow_add, div_mul_div_comm] using (Series.tendsto_value hq hα hu hf).mul (Series.tendsto_value hq hα hu hg)

theorem norm_value_le (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hf : Over q f) (hb : ∀ k, ‖PowerSeries.coeff k f‖ ≤ b) :
    ‖value q α f‖ ≤ b := by
  simpa using Series.norm_value_sub_le (s := 1) (P := 0) (b := b) hq hα hu hf (by simpa using bd_one) (by simp) (by simpa [Bd])

theorem value_at_zero (hq : Unital q) (f : K⟦X⟧) : value q 0 f = PowerSeries.constantCoeff f := by
  refine (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)).limUnder_eq
  simp [← coeff_zero_eq_eval_zero, PowerSeries.coeff_trunc, hn, hq.coeff_ne]

theorem value_stretch (h : Stable q Q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) (hf : Over q f) :
    value q α (stretch Q f) = value q (α ^ Q) f := by
  have ⟨ε, hε, b, w⟩ := hf
  have hQ := h.one_lt.ne_bot
  have hv := (h.norm_eval_pow hα).2 hu
  refine Series.value_eq_of_tendsto h.toUnital hα hu (hf.stretch h) (fun n => expand K Q q ^ n) (fun n => expand K Q (numer q n f))
    (fun n => by simpa [Series.coe_expand hQ] using (h.bd.stretch Q).unit_pow n) (by simp [hv]) (Series.tendsto_decay hε b)
    (fun n => ((within_iff_numer.1 w n).stretch Q).congr (by simp [Series.coe_expand hQ, Series.stretch_eq hQ])) ?_
  simpa using Series.tendsto_value h.toUnital (by simpa using pow_le_one₀ (norm_nonneg α) hα) hv hf

noncomputable def Unital.valueHom (hq : Unital q) (hα : ‖α‖ ≤ 1) (hu : ‖q.eval α‖ = 1) : hq.dagger →ₐ[K] K where
  toFun f := value q α f
  map_one' := by simpa using value_coe hq hα hu 1
  map_mul' f g := value_mul hq hα hu f.2 g.2
  map_zero' := by simpa using value_coe hq hα hu 0
  map_add' f g := value_add hq hα hu f.2 g.2
  commutes' c := by simpa using value_coe hq hα hu (C c)

end PCurvatureTheory.Trace
