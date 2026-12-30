import PCurvature.GaussianExtension.DistancesAndMinors
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.RingTheory.PowerSeries.Basic

namespace PCurvatureTheory.Gain
open Metric Filter Fintype PowerSeries

structure Ladder {τ : Type} [Fintype τ] [DecidableEq τ] (C N : ℕ) (S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧) : Prop where
  mono (t) : Monotone (S t)
  coeff_le (t k) : ∀ y ∈ S t k, ∀ j, ‖coeff j y‖ ≤ C ^ (k + j)
  span (t k) : N ≤ k → ‖t‖ ≤ 2 ^ k → ∃ s : Finset ℂ⟦X⟧, s.card ≤ C * k ∧ S t k ⊆ Submodule.span ℂ (s : Set ℂ⟦X⟧)
  extend (t) (k R : ℕ) (i) : N ≤ k → ‖t‖ ≤ 2 ^ k → 0 < R → ∀ y ∈ S t k, ∃ Y : ℂ → ℂ⟦X⟧, (2 : ℂ) ^ (C * R ^ 2 * k) • Y (t i) = y ∧
    (∀ j, DifferentiableOn ℂ (fun z => coeff j (Y z)) (closedBall 0 (2 ^ (R * k)))) ∧
      ∀ z ∈ closedBall 0 (2 ^ (R * k)), Y z ∈ S (Function.update t i z) (C * k)

namespace Rungs
open Module

theorem interpolate {r ρ δ : ℝ} {L : ℕ} {f : ℂ → ℂ} (hr : 2 * L + 4 ≤ r) (hρ : r ≤ ρ) (hδ : 0 ≤ δ) (hf : DifferentiableOn ℂ f (closedBall 0 ρ))
    (big : ∀ z ∈ closedBall 0 ρ, ‖f z‖ ≤ ρ ^ L * δ) (node : ∀ a < L, ‖f a‖ ≤ δ) {z : ℂ} (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ (r ^ 3) ^ L * δ := by
  induction L generalizing f δ with
  | zero => simpa using big z (by simpa using hz.trans hρ)
  | succ L ih =>
    push_cast at hr
    have L0 : (0 : ℝ) ≤ L := L.cast_nonneg
    have r0 : 0 < r := by linarith
    have ρ0 : 0 < ρ := by linarith
    have hL := node L L.lt_succ_self
    have hg := (Complex.differentiableOn_dslope (c := L) (closedBall_mem_nhds_of_mem (by simp; linarith))).2 hf
    have eq (z : ℂ) : ‖z - L‖ * ‖dslope f L z‖ = ‖f z - f L‖ := by rw [← sub_smul_dslope, norm_smul]
    have := ih (δ := r * δ) (by linarith) (by positivity) hg (fun z hz => ?_) fun a ha => ?_
    · have h : ‖z - L‖ ≤ 2 * r := (norm_sub_le _ _).trans (by simp; linarith)
      have one : 1 ≤ (r ^ 3) ^ L * r ^ 2 := by rw [← pow_mul, ← pow_add]; exact one_le_pow₀ (by linarith)
      calc ‖f z‖ ≤ 1 * ‖f L‖ + ‖z - L‖ * ‖dslope f L z‖ := by rw [eq, one_mul]; exact norm_le_insert' _ _
        _ ≤ (r ^ 3) ^ L * r ^ 2 * δ + (r - 1) * r * ((r ^ 3) ^ L * (r * δ)) := by gcongr <;> nlinarith
        _ = _ := by ring
    · refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hg.diffContOnCl_ball le_rfl) (fun z hz => ?_) (by rwa [closure_ball _ ρ0.ne'])
      rw [frontier_ball _ ρ0.ne', mem_sphere_zero_iff_norm] at hz
      have h : ρ / 2 ≤ ‖z - L‖ := (norm_sub_norm_le _ _).trans' (by simp; linarith)
      have one : 1 ≤ ρ ^ (L + 1) := one_le_pow₀ (by linarith)
      refine le_of_mul_le_mul_left ?_ (half_pos ρ0)
      calc _ ≤ ‖f z - f L‖ := by rw [← eq]; gcongr
        _ ≤ 2 * (ρ ^ (L + 1) * δ) := by nlinarith [norm_sub_le (f z) (f L), big z (by simp [hz])]
        _ = ρ / 2 * (ρ ^ L * (4 * δ)) := by ring
        _ ≤ _ := by gcongr; linarith
    · have h : 1 ≤ ‖(a - L : ℂ)‖ := by rw [norm_sub_rev, ← Nat.cast_sub ha.le, Complex.norm_natCast, Nat.one_le_cast]; omega
      nlinarith [eq a, norm_sub_le (f a) (f L), node a (by omega), norm_nonneg (dslope f L a)]

variable (σ : Type) [Fintype σ] {τ : Type} [Fintype τ] [DecidableEq τ] {C N W k k' : ℕ} {S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧}

noncomputable def tensor (W : ℕ) : MultilinearMap ℂ (fun _ : σ => ℂ⟦X⟧) ((σ → Fin W) → ℂ) :=
  .pi fun j => (MultilinearMap.mkPiAlgebra ℂ σ ℂ).compLinearMap fun s => coeff (j s)

theorem tensor_apply (y : σ → ℂ⟦X⟧) (j) : tensor σ W y j = ∏ s, coeff (j s) (y s) := rfl

def prods (S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧) (W k : ℕ) : Set ((σ → Fin W) → ℂ) :=
  {v | ∃ t, ‖t‖ ≤ 2 ^ k ∧ ∃ y : σ → ℂ⟦X⟧, (∀ s, y s ∈ S t k) ∧ tensor σ W y = v}

theorem prods_mono (h : Ladder C N S) (le : k ≤ k') : prods σ S W k ⊆ prods σ S W k' :=
  fun _ ⟨t, ht, y, hy, e⟩ => ⟨t, ht.trans (pow_le_pow_right₀ one_le_two le), y, fun s => h.mono t le (hy s), e⟩

variable [DecidableEq σ]

theorem prods_le (h : Ladder C N S) : ∀ v ∈ prods σ S W k, ‖v‖ ≤ ((C + 1) ^ (k + W)) ^ card σ := by
  rintro _ ⟨t, -, y, hy, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [tensor_apply, norm_prod, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with s
  refine (h.coeff_le t k _ (hy s) _).trans ?_
  exact pow_le_pow_left₀ (by positivity) (by simp) _ |>.trans (pow_le_pow_right₀ (a := (C + 1 : ℝ)) (by simp) (by simp))

theorem grid (C : ℕ) (A : Finset τ) : ∃ D > 0, ∀ {N W L R k : ℕ} {S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧}, Ladder C N S → N ≤ k → 2 * L + 4 ≤ N → 0 < R →
    ∀ (φ : Dual ℂ ((σ → Fin W) → ℂ)) {δ : ℝ}, 0 ≤ δ →
    (∀ (g : τ → Fin L) (y : σ → ℂ⟦X⟧), (∀ s, y s ∈ S (fun i => (g i : ℕ)) (D * k)) → φ (tensor σ W y) = 0) →
    (∀ v ∈ prods σ S W (D * R * k), ‖φ v‖ ≤ (2 ^ (R * k)) ^ L * δ) → ∀ t : τ → ℂ, ‖t‖ ≤ 2 ^ k → (∀ i ∉ A, ∃ a : Fin L, t i = (a : ℕ)) →
    ∀ y : σ → ℂ⟦X⟧, (∀ s, y s ∈ S t k) → ‖φ (tensor σ W y)‖ ≤ 2 ^ (D * (R ^ 2 + L) * k) * δ := by
  induction A using Finset.induction with
  | empty =>
    refine ⟨1, one_pos, fun _ _ _ _ φ δ hδ zero _ t _ ht y hy => ?_⟩
    choose g hg using fun i => ht i (by simp)
    rw [zero g y (by simpa [← hg]), norm_zero]; positivity
  | insert i A _ ih =>
    obtain ⟨D, D0, ih⟩ := ih
    obtain ⟨D', hD'⟩ : ∃ D', D' = D * (C + 1) + (card σ * C + 3) := ⟨_, rfl⟩
    refine ⟨D', by omega, fun {N W L R k S} h hk hL hR φ δ hδ zero big t ht on y hy => ?_⟩
    have le : D * (C + 1) ≤ D' := by omega
    have lt : C < D' := by nlinarith
    choose Y eq holo mem using fun s => h.extend t k R i hk ht hR _ (hy s)
    have two {a b : ℕ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b := pow_le_pow_right₀ one_le_two h
    have hr : (2 * L + 4 : ℝ) ≤ 2 ^ k := mod_cast (hL.trans hk).trans k.lt_two_pow_self.le
    have hρ := two (Nat.le_mul_of_pos_left k hR)
    have upd {z : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hr : 2 ^ k ≤ r) : ‖Function.update t i z‖ ≤ r :=
      (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hz)).2 fun j => by
        by_cases e : j = i <;> simp [e, hz, (norm_le_pi_norm t j).trans (ht.trans hr)]
    have := interpolate (f := fun z => φ (tensor σ W (Y · z))) (δ := 2 ^ (D * (R ^ 2 + L) * ((C + 1) * k)) * δ) hr hρ (by positivity) ?_
      (fun z hz => ?_) (fun a ha => ?_) ((norm_le_pi_norm t i).trans ht)
    · rw [← funext eq, MultilinearMap.map_smul_univ, map_smul, norm_smul]
      grw [this]
      simp only [Finset.prod_const, norm_pow, Complex.norm_ofNat, ← pow_mul, ← mul_assoc, ← pow_add, Finset.card_univ]
      refine mul_le_mul_of_nonneg_right (two (Nat.le.intro (k := (card σ * C * L + 3 * R ^ 2) * k) ?_)) hδ
      rw [hD']; ring
    · exact φ.toContinuousLinearMap.differentiable.comp_differentiableOn (f := fun z => tensor σ W (Y · z))
        (differentiableOn_pi.2 fun j => by simp only [tensor_apply]; exact .fun_finsetProd fun s _ => holo s _)
    · refine (big _ ⟨_, (upd (mem_closedBall_zero_iff.1 hz) hρ).trans (two ?_), _, fun s => h.mono _ ?_ (mem s z hz), rfl⟩).trans ?_
      · gcongr; nlinarith
      · gcongr; nlinarith
      · gcongr; exact le_mul_of_one_le_left hδ (one_le_pow₀ one_le_two)
    · have small : ‖(a : ℂ)‖ ≤ 2 ^ k := hr.trans' (by norm_cast; omega)
      refine ih h (by nlinarith) hL hR φ hδ (fun g y hy => zero g y fun s => h.mono _ ?_ (hy s))
        (fun v hv => (big v (prods_mono σ h ?_ hv)).trans ?_) _ ((upd small le_rfl).trans (two (by nlinarith))) (fun j hj => ?_) _
        fun s => h.mono _ (by nlinarith) (mem s a (mem_closedBall_zero_iff.2 (small.trans hρ)))
      · grw [← le, mul_assoc]
      · grw [← le]; exact le_of_eq (by ring)
      · gcongr; exacts [one_le_two, by nlinarith]
      · by_cases e : j = i
        · exact ⟨⟨a, ha⟩, by simp [e]⟩
        · simpa [e] using on j (by simp [e, hj])

theorem step (C : ℕ) (hd : card τ ≤ 2 * card σ) : ∃ D > 0, ∀ R ≥ D, ∀ᶠ N in atTop, ∀ (W k : ℕ) (S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧), Ladder C N S → N ≤ k →
    Near (D * (R ^ 2 * k) ^ card σ) (2⁻¹ ^ (24 * R ^ 2 * k)) (prods σ S W k) (prods σ S W (D * R * k)) := by
  classical
  obtain ⟨D, D0, H⟩ := grid σ C (.univ : Finset τ)
  refine ⟨((D + 25) ^ 2 * C * D) ^ card σ + D * (D + 25), by positivity, fun R hR => ?_⟩
  replace hR : D * (D + 25) ≤ R := le_of_add_le_right hR
  have R0 : 0 < R := hR.trans_lt' (by positivity)
  set L := (D + 25) * R with hL
  filter_upwards [eventually_ge_atTop (2 * L + 4)] with N hN W k S h hk
  have hk' : N ≤ D * k := by nlinarith
  choose T dim span using fun g : τ → Fin L => h.span (fun i => (g i : ℕ)) (D * k) hk' <|
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by have := (D * k).lt_two_pow_self; norm_cast; omega
  refine ⟨.span ℂ (.range fun p : Σ g, σ → T g => tensor σ W fun s => p.2 s), (finrank_range_le_card _).trans ?_, ?_⟩
  · calc _ ≤ ∑ _g : τ → Fin L, (C * (D * k)) ^ card σ := by simp only [card_sigma, card_fun, card_coe]; gcongr; exact dim _
      _ = L ^ card τ * (C * (D * k)) ^ card σ := by simp
      _ ≤ L ^ (2 * card σ) * (C * (D * k)) ^ card σ := by gcongr
      _ = ((D + 25) ^ 2 * C * D) ^ card σ * (R ^ 2 * k) ^ card σ := by rw [pow_mul, ← mul_pow, ← mul_pow, hL]; congr 1; ring
      _ ≤ _ := Nat.mul_le_mul_right _ le_self_add
  rintro _ ⟨t, ht, y, hy, rfl⟩ φ hφ M hM big
  refine (H h hk hN R0 φ (δ := M / (2 ^ (R * k)) ^ L) (by positivity) (fun g y hy => ?_) (fun v hv => ?_) t ht (by simp) y hy).trans ?_
  · choose c hc using fun s => Submodule.mem_span_finset'.1 (span g (hy s))
    refine (Submodule.mem_dualAnnihilator _).1 hφ _ ?_
    simp only [← funext hc, MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
    exact sum_mem fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g, p⟩, rfl⟩)
  · rw [mul_div_cancel₀ _ (by positivity)]
    exact big v (prods_mono σ h (by gcongr; exact (Nat.le_mul_of_pos_right D (by omega)).trans le_add_self) hv)
  · rw [inv_pow, inv_mul_eq_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_comm _ M, mul_assoc, ← pow_add, ← pow_mul]
    gcongr
    · exact one_le_two
    · rw [hL]; nlinarith [Nat.mul_le_mul_right (R * k) hR]

theorem climb (C : ℕ) (hd : card τ ≤ 2 * card σ) : ∃ D > 0, ∀ J : ℕ, ∃ A > 0, ∀ u a : ℕ, 0 < a → A * a ≤ u → ∀ᶠ N in atTop,
    ∀ (W e : ℕ) (S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧), Ladder C N S → D * (u * N) ^ card σ ≤ e → ∀ (j : Fin (2 * e) → σ → Fin W) (M : ℝ), 0 ≤ M →
      (∀ x, (∀ i, x i ∈ prods σ S W (u * N)) → ‖minor j x‖ ≤ M ^ (2 * e)) →
      ∀ x, (∀ i, x i ∈ prods σ S W (a * N)) → ‖minor j x‖ ≤ ((2⁻¹ ^ (u * N)) ^ J * M) ^ (2 * e) := by
  obtain ⟨D, D0, H⟩ := step σ C hd
  refine ⟨D, D0, fun J => ?_⟩
  induction J with
  | zero =>
    refine ⟨1, one_pos, fun u a _ le => .of_forall fun N W e S h _ j M _ top x hx => ?_⟩
    simpa using top x fun i => prods_mono σ h (by nlinarith) (hx i)
  | succ J ih =>
    obtain ⟨A, A0, ih⟩ := ih
    refine ⟨(A * D) ^ 2, by positivity, fun u a a0 le => ?_⟩
    obtain ⟨R, hR, lo, hi⟩ : ∃ R, A * D ≤ R ∧ R ^ 2 * a ≤ u ∧ u < (R + 1) ^ 2 * a := ⟨(u / a).sqrt,
      Nat.le_sqrt'.2 ((Nat.le_div_iff_mul_le a0).2 le), (Nat.le_div_iff_mul_le a0).1 (Nat.sqrt_le' _), (Nat.div_lt_iff_lt_mul a0).1 (Nat.lt_succ_sqrt' _)⟩
    have R0 : 0 < R := hR.trans_lt' (by positivity)
    have u0 : 0 < u := lo.trans_lt' (by positivity)
    filter_upwards [H R (by nlinarith), ih u (D * R * a) (by positivity) (by nlinarith [Nat.mul_le_mul_right (R * a) hR]), eventually_gt_atTop 0]
      with N H ih N0 W e S h he j M hM top x hx
    have near := (H W (a * N) S h (by nlinarith)).mono (e' := e) (γ' := (2⁻¹ ^ (u * N)) ^ 6) (by grw [← he, ← lo, mul_assoc]) <| by
      rw [← pow_mul]
      refine pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_
      grw [hi, show R + 1 ≤ 2 * R by omega]; exact le_of_eq (by ring)
    have θ1 : (2⁻¹ : ℝ) ^ (u * N) ≤ 2⁻¹ := pow_le_of_le_one (by norm_num) (by norm_num) (by positivity)
    have θ0 : 0 ≤ (2⁻¹ : ℝ) ^ (u * N) := by positivity
    generalize (2⁻¹ : ℝ) ^ (u * N) = θ at *
    rw [mul_assoc _ a] at ih
    calc _ ≤ _ := near.alternating_le (prods_mono σ h (Nat.le_mul_of_pos_left _ (by positivity))) (isBounded_iff_forall_norm_le.2 ⟨_, prods_le σ h⟩)
          (by positivity) (by grw [θ1]; norm_num) (minor j) (by positivity) (ih W e S h he j M hM top) hx
      _ = (4 * θ ^ 2 * (θ ^ (J + 1) * M)) ^ (2 * e) := by rw [show 2 * e - e = e by omega]; ring
      _ ≤ _ := by gcongr ?_ ^ _; exact mul_le_of_le_one_left (by positivity) (by nlinarith)

end Rungs

open Rungs in
theorem Ladder.gain (C : ℕ) (σ τ : Type) [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ] [DecidableEq τ] (h : card τ ≤ 2 * card σ)
    (G : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ w : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ S : (τ → ℂ) → ℕ → Set ℂ⟦X⟧, Ladder C N S →
      ∃ E : Submodule ℂ ((σ → Fin (w * N)) → ℂ), Module.finrank ℂ E ≤ ε * (w * N) ^ card σ ∧
        ∀ t, ‖t‖ ≤ 1 → ∀ y : σ → ℂ⟦X⟧, (∀ s, y s ∈ S t (C * N)) → ∃ z ∈ E, ∀ k : σ → Fin (w * N),
          ‖∏ s, coeff (k s) (y s) - z k‖ ≤ Real.exp (-G * (w * N)) := by
  obtain ⟨D, D0, H⟩ := climb σ C h
  obtain ⟨q, hq, hq'⟩ := ((eventually_ge_atTop (2 * D)).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop hε).eventually_ge_atTop (2 * D : ℝ))).exists
  obtain ⟨g, hg⟩ := exists_pow_lt_of_lt_one (x := Real.exp (-G) / (2 * (C + 1) ^ 2) ^ card σ) (y := 2⁻¹) (by positivity) (by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hg
  obtain ⟨A, A0, H⟩ := H (2 * q * g)
  have q0 : 0 < q := by omega
  filter_upwards [eventually_ge_atTop (A * (C + 1) * q), eventually_gt_atTop 0] with w hw w0
  obtain ⟨u, hu, lo, hi⟩ : ∃ u, A * (C + 1) ≤ u ∧ q * u ≤ w ∧ w < q * (u + 1) :=
    ⟨w / q, (Nat.le_div_iff_mul_le q0).2 hw, Nat.mul_div_le _ _, Nat.lt_mul_div_succ _ q0⟩
  have u0 : 0 < u := hu.trans_lt' (by positivity)
  filter_upwards [H u (C + 1) C.succ_pos hu, eventually_gt_atTop 0] with N H N0 S hS
  have dim : q * (u * N) ^ card σ ≤ (w * N) ^ card σ := by
    grw [← lo, mul_assoc, mul_pow q, ← Nat.le_self_pow card_ne_zero q]
  have size : 2 * (D * (u * N) ^ card σ) ≤ (2 ^ (w * N)) ^ card σ := by
    grw [← mul_assoc, hq, dim]; gcongr; exact Nat.lt_two_pow_self.le
  obtain ⟨E, hE, near⟩ := exists_subspace (m := 2 * (D * (u * N) ^ card σ)) (B := prods σ S (w * N) ((C + 1) * N))
    (Real.exp_pos (-G * (w * N))) fun j x hx => by
      refine (H _ _ S hS le_rfl j (((2 * (C + 1) ^ 2) ^ card σ) ^ (w * N)) (by positivity) (fun x hx => ?_) x hx).trans_lt ?_
      · refine (minor_le j (by positivity) fun i l => (norm_le_pi_norm _ l).trans
          (prods_le σ hS _ (prods_mono σ hS (k' := w * N) (by gcongr; nlinarith) (hx i)))).trans ?_
        refine pow_le_pow_left₀ (by positivity) ?_ _
        grw [size]
        push_cast
        generalize (C + 1 : ℝ) = c
        exact le_of_eq (by simp only [mul_pow, ← pow_mul]; ring)
      · refine pow_lt_pow_left₀ ?_ (by positivity) (by positivity)
        rw [mul_comm (-G), ← Nat.cast_mul, Real.exp_nat_mul]
        refine (pow_lt_pow_left₀ hg (by positivity) (by positivity)).trans_le' ?_
        rw [mul_pow (2⁻¹ ^ g : ℝ), ← pow_mul (2⁻¹ : ℝ), ← pow_mul (2⁻¹ : ℝ)]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) ?_) (by positivity)
        grw [hi, show u + 1 ≤ 2 * u by omega]; exact le_of_eq (by ring)
  refine ⟨E, ?_, fun t ht y hy => near _ ⟨t, ht.trans (one_le_pow₀ one_le_two), y, fun s => hS.mono t (by gcongr; omega) (hy s), rfl⟩⟩
  grw [hE, ← Nat.cast_mul, ← Nat.cast_pow, ← dim]
  push_cast
  grw [← mul_assoc, hq', mul_assoc]

end PCurvatureTheory.Gain
