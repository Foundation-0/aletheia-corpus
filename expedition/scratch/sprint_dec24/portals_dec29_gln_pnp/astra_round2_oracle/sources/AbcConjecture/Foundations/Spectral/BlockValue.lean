module

public import AbcConjecture.Foundations.Spectral.Array
public import AbcConjecture.Foundations.Spectral.Strain
public import AbcConjecture.Foundations.Spectral.RuledSurface
public import AbcConjecture.Foundations.Spectral.GeodesicHull
import AbcConjecture.Foundations.Spectral.BlockValue.Places

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace SpectralArray
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem move_const {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : PFun P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (at' T y') ≤ F.val (at' T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.move_all T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem val_le_log_card_mul_radius {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : PFun P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (at' T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := move_const F T (fun _ => z) y
  rw [F.onePlace T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_fun (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem val_marked_le {P : Type} (F : PFun P) (L : Fin 3 → (Leg → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : Leg → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : Leg → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * rest L k τ M x) ≠ 0) :
    F.val (at' (fun x : Leg → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * rest L k τ M x) y) ≤
      #M * F.val (at' (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (Leg → {i // i ∉ M} → Q) → ℚ := fun u => rest L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : Res (fun x : Leg → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * rest L k τ M x)
      (kr (tensorProdFamily (X := fun (_ : M) (_ : Leg) => Q) fun _ => L 0) R) :=
    Res.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, rest_congr L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.res hres y).trans ((F.mul_le _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.val_kroneckerPi _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (val_le_log_card_mul_radius F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_card_fun, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [Leg, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem val_lanes_le {P : Type} (F : PFun P) (L : Fin 3 → (Leg → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : Leg → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (at' (lanes L k τ) y) ≤ μ * (F.val (at' (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have ht0 : 0 ≤ t := (F.d_nonneg ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.g_le_sum y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : lanes L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : Leg → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * rest L k τ M x := funext fun x => by
    rw [lanes_eq_sum_rest L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : lanes L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.d_nonneg ..
    have hv := F.nonneg (at' (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.sum_le _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := val_marked_le F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (move_const F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem val_block_le {P : Type} (G : GeoPFun P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (Leg → Q) → ℚ)
    (τ : Counts g k) (μ : Site g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : Site g → P) (Φ : Joint g → P)
    (c : Site g → Leg → P) (y : End g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (at' (L 0) (c s)) ≤ σ)
    (harm : ∀ s l, G.d (z s) (Φ (arm s l)) ≤ 1 / g)
    (hstrain : ∑ s, ∑ l, G.d (G.geo (z s) (c s l) (1 / g)) (Φ (arm s l)) ≤ ε * g)
    (hend : ∀ e, G.d (Φ (port e)) (y e) ≤ ε) :
    G.val (at' (block L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (at' (L 0) fun l => G.geo (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.div (L 0) (fun _ => z s) (c s) _ hr fun l => G.geo_spec (z s) (c s l) _ hr
    rw [G.onePlace (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have hsite : ∀ s, G.val (at' (lanes L k fun c => τ s c) (Φ ∘ arm s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.geo (z s) (c s l) (1 / g)) (Φ (arm s l)) := fun s => by
    have h := val_lanes_le G.toPFun L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ arm s)
      (fun l => G.geo (z s) (c s l) (1 / g)) (harm s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.d_nonneg (G.geo (z s) (c s l) (1 / g)) (Φ (arm s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have hsites := (val_array_le G.toPFun _ Φ).trans (sum_le_sum fun s _ => hsite s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at hsites
  have hends : ∑ e, G.d (Φ (port e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => hend e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have hmove := move_const G.toPFun (block L τ) (Φ ∘ port) y
  rw [log_card_fun, Fintype.card_fin] at hmove
  have hkQ : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hstrain hkQ
  have h2 := mul_le_mul_of_nonneg_left hends hkQ
  unfold block at hmove ⊢
  simp only [Function.comp] at hmove hsites
  linarith

theorem block_value {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (Leg → Q) → ℚ) (τ : Counts (2 * m * h) k)
      (μ : Site (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : PFun (Grid m)) (σ : ℝ), OffDiag F.d →
      (∀ α, F.val (at' (L 0) (target α)) ≤ σ) →
      F.val (at' (block L τ) fun e => home (coarse e)) + h * k * q * Real.log (Fintype.card Q) * diagSum F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [strain (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, hstrain⟩ hm
  obtain ⟨γ, hγ, hruled⟩ :=
    ruled gridPos 2 κ two_pos hκ (corner m) (Block.gridPos_corner hm) Block.abs_gridPos_le
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : diagSum F.d < 8 * √2 - γ
  ·
    have hyp418 := val_le_log_card_mul_radius F (block L τ) (Block.centre m) (fun e => home (coarse e))
      fun _ => Block.centre_le hm hd _
    rw [log_card_fun] at hyp418
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hyp418
    have hσ0 : 0 ≤ σ := (F.nonneg _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at hyp418
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.hull
    simp only [diagSum, PFun.comap_d, not_lt] at hdiag
    obtain ⟨Φ, hlip, hnear⟩ := hruled G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := hstrain h hh G ι Φ hlip hnear
    have hval := val_block_le G hg L τ μ hμ (fun s => Φ (sitePos s)) (fun e => Φ (jointPos e))
      (fun s l => ι (target (cell s) l)) (fun e => ι (home (coarse e))) (fun s => hσ (cell s))
      (fun s l => (hlip _ _ (Block.abs_sitePos_le s) (Block.abs_jointPos_le _)).trans_eq (Block.arm_l1_length_eq s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (Block.diagSum_le hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add hval h1).trans_eq ?_
    ring

end SpectralArray

end AbcFoundations
