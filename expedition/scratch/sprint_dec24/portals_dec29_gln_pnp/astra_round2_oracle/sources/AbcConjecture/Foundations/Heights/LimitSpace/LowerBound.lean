module

public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
public import AbcConjecture.Foundations.Heights.Variables.Sizes
import AbcConjecture.Foundations.Heights.TwistBlocks.Twist

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

private theorem exists_depth (n : ℕ) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ eps' n r ≤ 1 ∧ c * eps' n r ≤ ε := by
  have h : Tendsto (fun r => c * eps' n r) atTop (𝓝 0) := by simpa using (tendsto_eps' n).const_mul c
  exact ((eventually_gt_atTop 0).and (((tendsto_eps' n).eventually_le_const one_pos).and
    (h.eventually_le_const hε))).exists

private theorem exists_rate (M A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists

private theorem rpow_mul_le {m v T : ℝ} (hm : 0 ≤ m) (hv : 0 < v) (h : m * v ≤ T) :
    m ^ (3 / 4 : ℝ) * v ≤ T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hv]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hv.le]
  gcongr

namespace LimitHeightInequalities
variable {R : Regime} {a b c : ℕ → ℕ} (W : LimitHeightInequalities R a b c)
set_option linter.unusedVariables false in
theorem exists_twist_gain (hn : 0 < R.n) (d : Datum R) : ∃ C : ℝ, ∀ (N : ℕ → ℕ), R.Exp (cst N) → (∀ i, 0 < N i) → ∀ ε > 0,
    ∃ τ : W.toLimData.Twist, (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (N i)) ∧ τ.bound ≤ ε ∧
      τ.m * τ.𝔞 ≤ C ∧ ∀ x, W.Lam d x - ε * nrm x ≤ τ.gain x := by
  set T := ∑ k, d.t k
  set M := ∑ k, nrm (TwistBlocks.om W d k)
  set s := √W.toLimData.z2
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => dist_nonneg
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨T * (M + s), fun N hN hN0 ε hε => ?_⟩
  obtain ⟨r, hr, hr₁, hr₂⟩ := exists_depth R.n (T * s) (half_pos hε)
  obtain ⟨v, hv, hv₁, hv₂⟩ := exists_rate M (5 * T ^ (3 / 4 : ℝ) * (M + s)) (half_pos hε)
  obtain ⟨τ, off, count, h𝔞, gain⟩ := TwistBlocks.exists_twist W d hN hN0 hr hv
  have h𝔞' : τ.𝔞 ≤ v * (M + s) := by
    rw [h𝔞]
    gcongr
    exact mul_le_of_le_one_left hs hr₁
  refine ⟨τ, fun k => Eventually.of_forall (off k), ?_, ?_, fun x => le_trans ?_ (gain x)⟩
  · calc τ.bound ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (v * (M + s)) := by
          rw [LimData.Twist.bound]
          gcongr
      _ = 5 * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) * (M + s) := by ring
      _ ≤ 5 * (T ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ)) * (M + s) := by
          gcongr 5 * ?_ * _
          exact rpow_mul_le τ.m.cast_nonneg hv count
      _ ≤ ε := by linarith
  · calc τ.m * τ.𝔞 ≤ τ.m * (v * (M + s)) := by gcongr
      _ = τ.m * v * (M + s) := by ring
      _ ≤ T * (M + s) := by gcongr
  · gcongr
    linarith

theorem Lam_le_D (hn : 0 < R.n) (d : Datum R) (x : W.X) : W.Lam d x ≤ W.D x := by
  obtain ⟨C, hC⟩ := W.exists_twist_gain hn d
  have hx : 0 ≤ nrm x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, -, bound, -, gain⟩ := hC 1 (Regime.exp_const 1) (fun _ => one_pos) (δ / (2 * nrm x + 1)) (by positivity)
  have small : δ / (2 * nrm x + 1) * (2 * nrm x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.twist_gain_le τ x, gain x, mul_le_mul_of_nonneg_right bound hx]

theorem limitSpace_lemma1 (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ}
    (h : ∀ α, R.HasSize (Z α) (z α)) {t : σ → ℝ}
    (ht : ∀ α, 0 ≤ t α ∧ t α ≤ R.sz (z α)) (hu : R.JointlyUniformResidues Z t) (x : W.X) :
    ∑ α, t α * ip x (W.toLimData.ζ 1 (Z α)) ≤ W.D x := by
  classical
  let e : ∀ k : {α // 0 < t α}, Unit ≃ {α // id α = k} := fun k =>
    ⟨fun _ => ⟨k, rfl⟩, fun _ => (), fun _ => rfl, fun α => Subtype.ext α.2.symm⟩
  have conf : ∀ k : {α // 0 < t α}, R.Config (fun α : {α // id α = k} => Z α.1) fun α => z α.1 := fun k => by
    convert Regime.Config.comp (h k) (e k).symm.toEmbedding using 2 with α α
    exacts [congrArg (fun β => Z β.1) α.2, congrArg (fun β => z β.1) α.2]
  let d : Datum R :=
    { σ := {α // 0 < t α}, ι := {α // 0 < t α}, blk := id, Z := fun α => Z α, z := fun α => z α,
      t := fun α => t α, t_pos := fun k => k.2, conf := conf
      card := fun k => (Finset.card_le_one.2 fun α hα β hβ =>
        (Finset.mem_filter.1 hα).2.trans (Finset.mem_filter.1 hβ).2.symm).trans one_le_two
      sz_pos := fun α => α.2.trans_le (ht α).2
      unif := fun Q h1 hQ => hu.comp (fun α => (h α).1 ()) (Function.Embedding.subtype _) Q h1
        (fun k => (hQ k).1) fun k => Or.inr (hQ k).2 }
  refine le_trans (le_of_eq ?_) (W.Lam_le_D hn d x)
  rw [← Finset.sum_filter_of_ne (p := fun α => 0 < t α) fun α _ hα =>
    (ht α).1.lt_of_ne' (left_ne_zero_of_mul hα), Finset.sum_subtype _ (p := fun α => 0 < t α) (by simp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← W.toLimData.K_reindex (LimData.Fam.of_config (conf k)) (e k)]
  rfl

theorem height_K_eq (hn : 0 < R.n) {σ : Type} [Fintype σ] {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (w : σ × Fin R.n → ℝ≥0) :
    W.D (W.K Z w) = ∑ α, mass R.n W.κ (fun j => w (α, j)) * R.sz (z α) := by
  refine le_antisymm (W.toLimData.D_K_le h.hasSize h.indepRes' w) (le_trans (le_of_eq ?_)
    (W.limitSpace_lemma1 hn h.hasSize (fun α => ⟨(h.2.1 α).sz_nonneg.1, le_rfl⟩) h.un _))
  exact Finset.sum_congr rfl fun α _ => by rw [W.toLimData.inner_cone_zeta_eq_mass (LimData.Fam.of_config h), mul_comm]

theorem height_K_eq' (hn : 0 < R.n) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) : W.toLimData.SClean 𝔭 Set.univ := by
  intro σ _ Z z hZ _
  have fam := LimData.Fam.of_config hZ
  refine W.toLimData.clean_of_additive h hd ?_
  rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ t
  rw [← W.toLimData.K_smul fam, ← W.toLimData.K_add fam, W.height_K_eq hn hZ, W.height_K_eq hn hZ, W.height_K_eq hn hZ,
    ← Finset.sum_add_distrib]
  simp only [mass, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
end LimitHeightInequalities

end AbcFoundations.Heights
