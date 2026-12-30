module

public import AbcConjecture.Foundations.Spectral.Liouville.NetAndAxes
public import AbcConjecture.Foundations.Spectral.Liouville.AuxiliaryDirectSum

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → E2} {e : Leg → Λ}

open Classical in
noncomputable def offPairs (e : Leg → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ OffAxes e z.1 z.2}

theorem mem_offPairs {p q : Λ} : (p, q) ∈ offPairs e ↔ p ≠ q ∧ OffAxes e p q := by simp [offPairs]

theorem offPairs_nonempty (he : ∀ l, pos (e l) = axisEnd l) : (offPairs e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_offPairs.2 ⟨fun h => ?_, offAxes_side he _ _⟩⟩
  simpa using axisEnd_injective ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem push_wires_tLe_of_scale_one (he : ∀ l, pos (e l) = axisEnd l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (exists_pow_mul_mem₂ : ∀ f : PFun Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ offPairs e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (at' (ℓ i) id) + ρ i * s ≤ f.val (at' b id))
    (h : ∀ f : PFun Λ, f.MonotoneModOne → (∀ p q, OffAxes e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (at' (ℓ i) id) + ρ i ≤ f.val (at' b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (at' x id) + f.val (at' b id)) :
    TensorLeModOne ThresholdClass.any (push e (crossingWiresTensor Q)) (kr x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine TensorLeModOne.of_points (hx.1.kr hb.1) (kronecker_ne_zero₂ hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (val_wires_le_sum_dist_mul_log f e Q).trans ?_
  obtain ⟨s, hs, hd, hval⟩ := exists_pow_mul_mem₂ f
  have hd' : ∀ p q, OffAxes e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.d_self, dist_self, mul_zero]
    · exact hd (p, q) (mem_offPairs.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (axes_le he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.nonneg (at' x id), f.nonneg (at' b id)]
  have h1 := h (f.scale s⁻¹ (inv_nonneg.2 hs.le)) (PFun.Mod.scale hf _ _)
    (fun p q hpq => by rw [PFun.scale_d, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [PFun.scale_val, PFun.scale_val, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (hval i hi)
      field_simp
  simp only [PFun.scale_val, PFun.scale_d, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem wire_exists_nat_le_log_le_add_one {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem exists_radius {ι : Type} [Fintype ι] (l : ι → Placed E2) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).nats) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).nats := fun i => (l i).natsLe_nats.nonneg
  have hS : 0 ≤ ∑ i, (l i).nats := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).nats + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).nats + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).nats + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem exists_net_family (F : Flat) (hF : F.MonotoneModOne) (hF' : F.Homog) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → Placed E2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → E2) (e : Leg → Λ) (π : E2 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = axisEnd l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : Placed E2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.nats ≤ N →
        (∀ G : Flat, G.MonotoneModOne → G.Homog → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          TensorLeModOne ThresholdClass.any (push e (crossingWiresTensor (Fin w))) (kr (pw ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (at' b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', hκκ, hκδ⟩ := exists_radius l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := three_cases F l hl hκ' hκδ
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := exists_finite_net hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => exists_integral_smul (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : PFun Λ) i, f.val (at' (ℓ i) id) = f.val (at' (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have hℓ₀ : ℓ i₀ ≠ 0 := push_ne_zero (smul_ne_zero (hq' i₀) h₀) _
  have hval₀ : ∀ f : PFun Λ, f.val (at' (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.onePlace _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, hcat⟩ := exists_gaugeDirectSum (A := fun i _ => ∀ v, (l i).X v) (E := offPairs e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.comap pos) (offPairs_nonempty he)
    (fun z hz => dist_pos.2 (hpos.ne (mem_offPairs.1 hz).1)) (fun z _ => by rw [PFun.comap_d, F.eucl])
    (fun i => (hint i).push _) hℓ₀
  obtain ⟨ϱ, hϱ⟩ := exists_nat_gt (2 * c / κ)
  have hϱ0 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) hϱ
  rw [div_lt_iff₀ hκ] at hϱ
  set M := ∑ i, (F.comap pos).val (at' (ℓ i) id)
  have hM : ∀ i, (F.comap pos).val (at' (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.comap pos).val (at' (ℓ i) id)) (fun i _ => PFun.nonneg _ _) (mem_univ i)
  have hM0 : 0 ≤ M := (PFun.nonneg _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have ht0 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 hϱ0, by linarith,
    fun x N v hx hx0 hy hN hxN hv => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := wire_exists_nat_le_log_le_add_one (mul_pos ht0 hN0)
  have hκN : 0 ≤ 2 * κ' * N := by positivity
  have hvN : v ≤ N := by
    have := F.le_nats (x.natsLe_nats.mono hxN) 0 zero_le_one fun u => by simpa [F.eucl] using hy u
    linarith [hv F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, huN, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le hN0.le (by linarith), fun _ => max_le⟩
  have hϱu : ϱ * u ≤ ϱ * N := by gcongr
  have hϱu0 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have hγw : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le hM0]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.comap pos).val (at' (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (PFun.nonneg _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, hb0, hY, hbz, hFb, exists_pow_mul_mem₂⟩ := hcat a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine push_wires_tLe_of_scale_one he _ ⟨(hx.push _).pw _, tensorPow_ne_zero (push_ne_zero hx0 _) _⟩ ⟨hb, hb0⟩ ℓ a _ exists_pow_mul_mem₂
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (at' x.T (π ∘ x.y)) := f.nonneg _
    have hϱx : 0 ≤ ϱ * f.val (at' x.T (π ∘ x.y)) := by positivity
    have hlog := Real.log_natCast_nonneg w
    have haxes := mul_le_mul_of_nonneg_right (axes_le (s := 1) he f zero_le_one (by simpa using hd)) hlog
    have hgauge := hfb i₀ hℓ₀
    rw [hval₀, hval₀] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy hxN hv f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h hlog]
    ·
      have h' : (F.comap pos).val (at' (ℓ i) id) + δ / 4 ≤ f.val (at' (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, PFun.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) hϱ0.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv hϱ0.le
    have h3 := mul_le_mul_of_nonneg_left hκκ (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (at' b pos) ≤ 32 * Real.log w - ϱ * u + c := hFb
    linarith

end Liouville

end AbcFoundations
