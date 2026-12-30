module

public import AbcConjecture.Foundations.Heights.LimitSpace.CongruentVariables
public import AbcConjecture.Foundations.Heights.Variables.Sizes

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.TwistBlocks
variable {R : Regime}

theorem exists_labels {ι : Type} [Fintype ι] (B : ι → ℕ) :
    ∃ (m : ℕ) (c : Fin m → ι), ∀ f : ι → ℝ, ∑ b, f (c b) = ∑ k, B k * f k := by
  let e := Fintype.equivFin (Σ k, Fin (B k))
  refine ⟨_, fun b => (e.symm b).1, fun f => ?_⟩
  rw [e.symm.sum_comp fun s => f s.1, Fintype.sum_sigma]
  simp

theorem exists_count {t v : ℝ} (ht : 0 < t) (hv : 0 < v) : ∃ B : ℕ, B * v < t ∧ t ≤ B * v + v := by
  obtain ⟨B, hB⟩ := Nat.exists_eq_add_one.2 (Nat.ceil_pos.2 (div_pos ht hv))
  have h₁ : (B : ℝ) < t / v := Nat.lt_ceil.1 (by omega)
  have h₂ := Nat.le_ceil (t / v)
  rw [hB, div_le_iff₀ hv] at h₂
  push_cast at h₂
  exact ⟨B, (lt_div_iff₀ hv).1 h₁, by linarith⟩

theorem exp_of_rate {u : ℕ → ℕ} {w : ℝ}
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : R.Exp (cst u) := by
  refine ⟨w + 1, ?_⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one w)), Regime.tendsto_J.eventually_gt_atTop 0] with i hi hJ
  rw [div_lt_iff₀ hJ] at hi
  simpa using (Real.le_exp_log (u i)).trans (Real.exp_le_exp.2 hi.le)

theorem two_le_of_rate {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i := by
  filter_upwards [h.eventually (lt_mem_nhds hw)] with i hi
  by_contra hu
  have : u i = 0 ∨ u i = 1 := by omega
  rcases this with e | e <;> simp [e] at hi

theorem admissible_of_pos_rate {u : ℕ → ℕ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) : (LimitPlaceIndex.fin u).IsAdmissiblePlace R :=
  ⟨two_le_of_rate hw h, exp_of_rate h, fun _ e => nomatch e⟩

theorem rate_prod_pow {κ : Type} (s : Finset κ) {u : κ → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i) {w : ℝ}
    (h : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w)) (r : ℕ) :
    Tendsto (fun i => Real.log (∏ b ∈ s, u b i ^ r : ℕ) / R.J i) (R.U : Filter ℕ) (𝓝 (∑ _b ∈ s, r * w)) := by
  refine (tendsto_finsetSum s fun b _ => (h b).const_mul (r : ℝ)).congr fun i => ?_
  rw [Nat.cast_prod, Real.log_prod fun b _ => by exact_mod_cast (pow_pos (h0 b i) r).ne', Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]

theorem congr_of_dvd {Q Q' : ℕ → ℕ} {Z Z' : IntVariableSeq} (h : R.Congr Q Z Z')
    (hd : ∀ᶠ i in (R.U : Filter ℕ), Q' i ∣ Q i) : R.Congr Q' Z Z' :=
  Regime.IsNegligible₂.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hd.mono fun _ hi =>
    measureReal_mono fun _ hω hc => hω (hc.of_dvd (Int.natCast_dvd_natCast.2 hi)))

theorem exists_groups (d : LimitHeightInequalities.Datum R) {m : ℕ} (c : Fin m → d.ι) {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ b with c b = k, r * w < d.t k) :
    ∃ H : Fin m → Set GroupSeq, Regime.IndepGroups H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, d.blk α = c b → R.Congr (fun i => u b i ^ r) (d.Z α) (g • d.Z α) := by
  refine Regime.indepGroups_keep_residues (fun α => (d.conf (d.blk α)).1 ⟨α, rfl⟩) d.blk c (fun b i => u b i ^ r) ?_
    (d.unif (fun k i => ∏ b with c b = k, u b i ^ r) (fun k i => ?_) fun k => ?_)
  · filter_upwards [eventually_all.2 fun b => two_le_of_rate hw (hu b)] with i hi
    exact ⟨fun b => (hi b).trans (Nat.le_self_pow hr.ne' _), fun b b' h => Nat.Coprime.pow r r (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) r
  · have rate := rate_prod_pow (Finset.univ.filter fun b => c b = k) h0 hu r
    exact ⟨exp_of_rate rate, (Regime.lim_eq rate).trans_lt (ht k)⟩

theorem exists_point (W : LimData R) {𝔖 : Set (ℕ → ℝ)} {Ps : ℕ → Finset ℕ} (hwin : ∀ i, Ps i ⊆ R.win i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.Good 𝔖 P)
    (ok : (LimitPlaceIndex.fin fun i => ∏ P ∈ Ps i, P).IsAdmissiblePlace R) {σ : Type} [Fintype σ] (hσ : Fintype.card σ ≤ 2)
    {z : σ → ℕ → ℝ} (hz : ∀ α, LimData.Tower R 𝔖 (z α) ∧ 0 < R.sz (z α)) {Z : σ → IntVariableSeq} (h : R.Config Z z)
    {r : ℕ} (hr : 0 < r) (G : Subgroup GroupSeq)
    (hG : ∀ g ∈ G, ∀ α, R.Congr (fun i => (∏ P ∈ Ps i, P) ^ r) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) ≤ eps' R.n r * r * √W.z2 := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : GroupSeq)⟩
  obtain ⟨p, fix, near⟩ := Hadamard.exists_fixed (G := G)
    (W.ν (.fin fun i => ∏ P ∈ Ps i, P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2)) (eps' R.n r * r * √W.z2)
    fun g => by
      rw [Subgroup.smul_def, ← W.ν_g _ _ _ ok, W.g_smul, W.K_g _ _ _ fun α => ⟨_, h.hasSize α⟩, dist_comm]
      refine W.block_le Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hwin i hP)).2) ok fun P hP => ?_
      refine W.dist_nu_of_congr_block (hP.mono fun i hi => hwin i hi) (hgood P hP) hσ hz h (h.smul g) hr fun α => ?_
      exact congr_of_dvd (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) r)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, near⟩

end AbcFoundations.Heights.TwistBlocks
