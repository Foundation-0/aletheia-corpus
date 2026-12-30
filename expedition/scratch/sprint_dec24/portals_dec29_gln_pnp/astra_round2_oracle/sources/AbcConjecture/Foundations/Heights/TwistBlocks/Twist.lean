module

public import AbcConjecture.Foundations.Heights.TwistBlocks.Blocks

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.TwistBlocks
variable {R : Regime} {a b c : ℕ → ℕ}

noncomputable def om (W : LimitHeightInequalities R a b c) (d : LimitHeightInequalities.Datum R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.blk α = k} => d.Z α) fun p => top R.n 1 p.2

def sizes (d : LimitHeightInequalities.Datum R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem exists_places (W : LimitHeightInequalities R a b c) (d : LimitHeightInequalities.Datum R) {N : ℕ → ℕ} (hN : R.Exp (cst N))
    (hN0 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (LimitPlaceIndex.fin (u β)).IsAdmissiblePlace R ∧ (LimitPlaceIndex.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set GroupSeq, Regime.IndepGroups H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • om W d (l β))) ≤ eps' R.n r * r * √W.toLimData.z2 := by
  obtain ⟨𝒢, hwin, hmost, hgood⟩ := W.good (sizes d) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, hoff, hrate⟩ := R.exists_blocks 𝒢 hwin hmost N hN hN0 m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hwin i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongr⟩ := exists_groups d l (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hrate hcop hr ht
  have point := fun β => (hH.subgroup β).elim fun G hG => (exists_point W.toLimData (𝔖 := sizes d)
    (fun i => (hPs β i).trans (hwin i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (admissible_of_pos_rate hw (hrate β)) ((Fintype.card_subtype _).trans_le (d.card (l β)))
    (fun α => ⟨fun k => ⟨(α, k), rfl⟩, d.sz_pos α⟩) (d.conf (l β)) hr G
    fun g hg α => hcongr β g (hG ▸ hg) α α.2).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix near using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨admissible_of_pos_rate hw (hrate β), Regime.lim_eq (hrate β)⟩, hcop,
    fun β i => ?_, fun β i => ?_, ⟨H, hH, fix⟩, near⟩
  · refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
      fun P hP => (prime β i P hP).squarefree
    exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
  · exact Nat.Coprime.prod_left fun P hP => (prime β i P hP).coprime_iff_not_dvd.2 (hoff β i P hP)

theorem le_busemann_of_near (W : LimData R) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (near : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * ip x ω - nrm x * e ≤ W.auxiliaryFunction₃ 𝔭 x p := by
  have h₁ := W.inner_le_busemann 𝔭 x (r • ω) h
  have h₂ := W.lipschitz_busemann_sub_le_norm_mul_dist h x (W.ν 𝔭 (r • ω)) p
  have h₃ := mul_le_mul_of_nonneg_left near (dist_nonneg : 0 ≤ nrm x)
  rw [BoxCone.cone_inner_smul_right] at h₁
  rw [dist_comm] at h₂
  linarith

theorem dist_base_le (W : LimData R) {𝔭 : LimitPlaceIndex} (h : 𝔭.IsAdmissiblePlace R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (near : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * nrm ω + e := by
  have h₁ := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.ν_nrm 𝔭 _ h, BoxCone.nrm_smul] at h₁
  linarith

theorem Lam_sub_le (W : LimitHeightInequalities R a b c) (d : LimitHeightInequalities.Datum R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.Lam d x - v * (∑ k, nrm (om W d k)) * nrm x ≤ ∑ k, s k * ip x (om W d k) := by
  rw [LimitHeightInequalities.Lam, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := mul_le_mul (hs k) (BoxCone.abs_cone_inner_le x (om W d k)) (abs_nonneg _) ((abs_nonneg _).trans (hs k))
  rw [← abs_mul] at h
  have := (le_abs_self _).trans h
  unfold om at this ⊢
  linarith

theorem exists_twist (W : LimitHeightInequalities R a b c) (d : LimitHeightInequalities.Datum R) {N : ℕ → ℕ} (hN : R.Exp (cst N))
    (hN0 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (hv : 0 < v) :
    ∃ τ : W.toLimData.Twist, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, nrm (om W d k) + eps' R.n r * √W.toLimData.z2) ∧
      ∀ x, W.Lam d x - (v * ∑ k, nrm (om W d k) + (∑ k, d.t k) * (eps' R.n r * √W.toLimData.z2)) * nrm x ≤
        τ.gain x := by
  choose B hB hB' using fun k => exists_count (d.t_pos k) hv
  obtain ⟨m, l, hl⟩ := exists_labels B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hrw : r * (v / r) = v := mul_div_cancel₀ v hr'.ne'
  have fibre : ∀ k, ∑ β with l β = k, r * (v / r) < d.t k := fun k => by
    rw [hrw, Finset.sum_filter, hl fun k' => if k' = k then v else 0]
    simpa using hB k
  obtain ⟨u, pt, ok, cop, sqf, off, fixed, near⟩ := exists_places W d hN hN0 l (div_pos hv hr') hr fibre
  set e := eps' R.n r * √W.toLimData.z2 with he
  have he0 : 0 ≤ e := by
    rw [he, eps']
    positivity
  have near' : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • om W d (l β))) ≤ r * e := fun β =>
    (near β).trans_eq (by rw [he]; ring)
  have count : m * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this
    exact this.trans_le (Finset.sum_le_sum fun k _ => (hB k).le)
  have h𝔞 : ∀ β, (LimitPlaceIndex.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (∑ k, nrm (om W d k) + e) := fun β => by
    have h₁ := dist_base_le W.toLimData (ok β).1 _ _ (near' β)
    have h₂ : nrm (om W d (l β)) ≤ ∑ k, nrm (om W d k) :=
      Finset.single_le_sum (f := fun k => nrm (om W d k)) (fun _ _ => dist_nonneg) (Finset.mem_univ _)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans ?_) hv.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
    gcongr
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => cop i h, sqf, fixed, _, h𝔞⟩,
    off, count, rfl, fun x => ?_⟩
  have one : ∀ β, v * ip x (om W d (l β)) - v * (e * nrm x) ≤ (LimitPlaceIndex.fin (u β)).depth R * W.auxiliaryFunction₃ _ x (pt β) :=
    fun β => by
      rw [(ok β).2]
      refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_left (le_busemann_of_near W.toLimData (ok β).1 x _ _ (near' β)) (div_pos hv hr').le)
      rw [NNReal.coe_natCast]
      field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_sub_distrib, hl fun k => v * ip x (om W d k), Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, ← mul_assoc] at total
  have round := Lam_sub_le W d (s := fun k => B k * v) (v := v)
    (fun k => abs_le.2 ⟨by linarith [hB k], by linarith [hB' k]⟩) x
  have tail := mul_le_mul_of_nonneg_right count (mul_nonneg he0 (dist_nonneg : 0 ≤ nrm x))
  simp only [mul_assoc] at round total tail
  refine le_trans ?_ total
  linarith

end AbcFoundations.Heights.TwistBlocks
