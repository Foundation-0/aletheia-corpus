module

public import AbcConjecture.Foundations.Places.Real.Limits

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace RealTag
open Arith
variable {A : Arith} {σ : RScale} {d : Degree A} (R : (sys d σ).Real)
  {𝔏 : Type} [RkLat 𝔏] (𝔘 : RkLat.IsUltra σ.𝒰 (fun _ => A.M.Sub Unit) 𝔏)
  {lam : ℕ → ℕ} {c : ℕ} {y z : ℕ → A.M.F}

theorem tendsto_bInf (hl : Fits σ lam) {r' r : ℕ → ℕ} {x : ℕ → ℚ} {ξ : ℝ≥0}
    (h : ∀ J, A.Fin' (y J) ∧ A.Fin' (z J) ∧ HarderNarasimhan.IsIntegerLabel (y J) (r' J) ∧ HarderNarasimhan.IsIntegerLabel (z J) (r J) ∧
      r' J ≤ c * lam J ∧ r J ≤ c * lam J ∧ 1 ≤ |x J|)
    (hx : Tendsto (fun J => lam J * Real.log |(x J : ℝ)| / σ.u J) σ.𝒰 (𝓝 ξ)) :
    Tendsto (fun J => d.bInf (y J) (z J) (r' J) (r J) (x J) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((place R 𝔘).b (cls 𝔘 lam y) ((place R 𝔘).nu (ξ • cls 𝔘 lam z)))) := by
  obtain ⟨l, floored, hU, hb⟩ := exists_tower (d := d) R 𝔘 hl (c := c)
    (fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2⟩) hx
  have vol : R.C.toNormSys.vol (R.U l) = (ξ • cls 𝔘 lam z).mean := hU ▸ (place R 𝔘).vol_nuTilde _
  have hz : A.IsNarrowFiltrationSeq lam c z := slim_of_isIntegerLabel_le fun J => ⟨(h J).2.1, (h J).2.2.2.1, (h J).2.2.2.2.2.1⟩
  refine (tendsto_sum_bFin_of_centringLineBundle R 𝔘 hl floored (c := c) (fun J => ⟨(h J).1, (h J).2.2.1, (h J).2.2.2.2.1⟩) _
    (by rw [vol, hU]; exact (place R 𝔘).nu_pt _) (vol ▸ tendsto_mean_mul_log 𝔘 hl hz hx)).congr fun J => ?_
  simp only [hb J _ ((h J).1.2 _), Degree.bInf]

theorem sum_bFin_box {ι : Type} [Fintype ι] {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ} (h₀ : A.Word S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {y z : A.M.F} {r : ℕ} (hr : 1 ≤ r) (fy : A.Fin' y) (fz : A.Fin' z)
    (hy : HarderNarasimhan.IsIntegerLabel y r) (hz : HarderNarasimhan.IsIntegerLabel z r) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.bFin S₀ t (y.step i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.bFin S₀ t (z.step i) -
        d.colInf y z - 24 * mg r * (4 * Fintype.card ι) ≤
      ∑ i ∈ Finset.Ioc (-((r + r : ℕ) : ℤ)) (r + r : ℕ), d.bFin S₀ t ((y ⊞₂ z).step i) := by
  have merge := d.merge one_pos (Nat.one_le_cast.2 hr) fy fz (mesh_iff_intLab.2 hy) (mesh_iff_intLab.2 hz)
    (fun U => d.bFin S₀ t U + d.deg U) (by rw [d.bFin_bot h₀, d.deg_bot, add_zero]) (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) (4 * Fintype.card ι) (by positivity)
    fun _ _ => d.bFin_deg_supermodular h₀ ht
  have D : ∀ {w : A.M.F} {r : ℕ}, HarderNarasimhan.IsIntegerLabel w r → d.D w = -∑ i ∈ Finset.Ioc (-(r : ℤ)) r, d.deg (w.step i) :=
    fun hw => by rw [Degree.D, hw.integral_step _ d.deg_bot d.deg_top]
  simp only [div_one, Nat.floor_natCast, one_mul, mul_one, Finset.sum_add_distrib] at merge
  rw [Degree.colInf, D hy, D hz, D (hy.box_mesh hz), mg, Nat.cast_add, ← two_mul]
  linarith

theorem col_inf_point (hl : Fits σ lam) (hc : 1 ≤ c) (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.colInf (y J) (z J) ≤ κ * (lam J * σ.u J))
    {n : R.C.X} (hn : n ∈ points R) (h0 : R.C.toNormSys.vol n.pt.1 = 0) :
    (place R 𝔘).b (cls 𝔘 lam y) n + (place R 𝔘).b (cls 𝔘 lam z) n - κ ≤
      (place R 𝔘).b (cls 𝔘 lam y ⊞₂ cls 𝔘 lam z) n := by
  obtain ⟨l, floored, hU⟩ := hn
  rw [hU] at h0
  have lim : ∀ {c : ℕ} {w : ℕ → A.M.F} {r : ℕ → ℕ}, (∀ J, r J = c * lam J) → A.IsNarrowFiltrationSeq lam c w → Tendsto (fun J =>
      (∑ i ∈ Finset.Ioc (-(r J : ℤ)) (r J), d.bFin (l.S J) (l.t J) ((w J).step i)) / (lam J * σ.u J)) σ.𝒰
      (𝓝 ((place R 𝔘).b (cls 𝔘 lam w) n)) := fun hr hw => by
    simpa only [h0, zero_mul, mul_zero, sub_zero] using tendsto_sum_bFin R 𝔘 hl floored
      (fun J => ⟨(hw J).1, hr J ▸ (hw J).2, (hr J).le⟩) n (by rw [h0, Closed.uniformizerPow_zero (R.mem l), hU])
  have err : Tendsto (fun J => 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J) σ.𝒰 (𝓝 0) := by
    refine (RScale.Cubic.add l.rank (RScale.Cubic.const_mul hl.le c)).tendsto_div (C := 96 * c) ?_
    filter_upwards [hl.ne_zero] with J hJ
    have one : (1 : ℝ) ≤ (c * lam J : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos hc (Nat.pos_of_ne_zero hJ))
    have m₀ : (0 : ℝ) ≤ l.m J := Nat.cast_nonneg _
    have log : 0 ≤ Real.log (2 * (c * lam J : ℕ)) := Real.log_nonneg (by linarith)
    rw [abs_of_nonneg (by positivity), mg, Nat.cast_add, ← one_mul (Real.log _)]
    gcongr <;> linarith
  have left := (((lim (fun _ => rfl) hy).add (lim (fun _ => rfl) hz)).sub_const κ).sub err
  rw [sub_zero] at left
  rw [← cls_box 𝔘 hl hy hz]
  refine le_of_tendsto_of_tendsto left (lim (r := fun J => c * lam J + c * lam J) (fun _ => (add_mul ..).symm)
    (hy.box hz)) ?_
  filter_upwards [h, hl.ne_zero, floored.map_eq_top, σ.eventually_pos] with J hκ hJ top hu
  have pos : (0 : ℝ) < lam J := by positivity
  have step := sum_bFin_box (d := d) (l.word J) top (Nat.mul_pos hc (Nat.pos_of_ne_zero hJ)) (hy J).1 (hz J).1
    (hy J).2 (hz J).2
  have e : 96 * c * (l.m J * Real.log (2 * (c * lam J : ℕ))) / σ.u J =
      24 * mg (c * lam J) * (4 * Fintype.card (Fin (l.m J))) / (lam J * σ.u J) := by
    rw [mg, Fintype.card_fin, Nat.cast_mul]
    field_simp
    ring
  rw [e, ← mul_div_cancel_right₀ κ (mul_pos pos hu).ne', ← add_div, ← sub_div, ← sub_div]
  gcongr
  linarith

theorem col_inf (hl : Fits σ lam) (hy : A.IsNarrowFiltrationSeq lam c y) (hz : A.IsNarrowFiltrationSeq lam c z) {κ : ℝ}
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), d.colInf (y J) (z J) ≤ κ * (lam J * σ.u J))
    (n) (hn : n ∈ (place R 𝔘).B) (h0 : (place R 𝔘).vol n = 0) :
    (place R 𝔘).b (cls 𝔘 lam y) n + (place R 𝔘).b (cls 𝔘 lam z) n - κ ≤
      (place R 𝔘).b (cls 𝔘 lam y ⊞₂ cls 𝔘 lam z) n := by
  obtain ⟨a, ha, lim⟩ := mem_closure_iff_seq_limit.1 (mem_closure_vol R hn h0)
  have cont : ∀ w, Tendsto (fun i => (place R 𝔘).b w (a i)) atTop (𝓝 ((place R 𝔘).b w n)) := fun w => by
    have near := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul (2 * nrm w)
    rw [mul_zero] at near
    exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun i => (place R 𝔘).abs_b_sub_right_le w (ha i).2 h0) near)
  exact le_of_tendsto_of_tendsto' (((cont _).add (cont _)).sub_const κ) (cont _) fun i => col_inf_point R 𝔘 hl
    (Nat.le_add_left 1 c) (hy.of_le (Nat.le_add_right c 1)) (hz.of_le (Nat.le_add_right c 1)) h (ha i).1 (ha i).2

end RealTag
end AbcFoundations
