module

public import AbcConjecture.Foundations.Heights.LimitSpace.Defs
import AbcConjecture.Foundations.Heights.Variables.Basic
import AbcConjecture.Foundations.Heights.DyadicMeans.Cancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

namespace LimData
variable {R : Regime} (W : LimData R)
private theorem depth_nonneg {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) : 0 ≤ 𝔭.depth R := h𝔭.2.1.tendsto_log.2
theorem crossDefect_nonneg {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (z x : W.X) : 0 ≤ W.cd 𝔭 z x := by
  rw [cd, BoxCone.ip_comm]
  exact sub_nonneg.2 (W.inner_le_busemann 𝔭 z x h𝔭)
theorem crossDefect_smul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (g : GroupSeq) (z x : W.X) : W.cd 𝔭 (g • z) (g • x) = W.cd 𝔭 z x := by
  rw [cd, cd, W.ν_g 𝔭 g x h𝔭, W.b_g 𝔭 g z _ h𝔭, W.inner_smul_invariant]
private theorem limitSpace_busemann_zero {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (p) : W.auxiliaryFunction₃ 𝔭 0 p = 0 := by
  rw [← BoxCone.zero_smul' (0 : W.X), W.b_smul 𝔭 0 0 p h𝔭, NNReal.coe_zero, zero_mul]
theorem lipschitz_busemann_sub_le_norm_mul_dist {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x : W.X) (p q) : W.auxiliaryFunction₃ 𝔭 x p - W.auxiliaryFunction₃ 𝔭 x q ≤ nrm x * dist p q := by
  simpa only [W.limitSpace_busemann_zero h𝔭, sub_zero] using W.b_lip 𝔭 x 0 p q h𝔭
theorem lipschitz_busemann_sub_le_dist_mul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x y : W.X) (p) :
    W.auxiliaryFunction₃ 𝔭 x p - W.auxiliaryFunction₃ 𝔭 y p ≤ dist x y * dist p (W.ν 𝔭 0) := by
  simpa only [W.b_base 𝔭 _ h𝔭, sub_zero] using W.b_lip 𝔭 x y p (W.ν 𝔭 0) h𝔭
theorem continuous_busemann {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) : Continuous fun q : W.X × W.B 𝔭 => W.auxiliaryFunction₃ 𝔭 q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun p => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (g := fun q => dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2)
    (fun _ => dist_nonneg) (fun q => ?_) ?_
  · have h₁ := W.lipschitz_busemann_sub_le_dist_mul h𝔭 q.1 p.1 q.2
    have h₂ := W.lipschitz_busemann_sub_le_dist_mul h𝔭 p.1 q.1 q.2
    have h₃ := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 p.1 q.2 p.2
    have h₄ := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 p.1 p.2 q.2
    rw [dist_comm p.1 q.1] at h₂
    rw [dist_comm p.2 q.2] at h₄
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · exact (by fun_prop : Continuous fun q : W.X × W.B 𝔭 =>
      dist q.1 p.1 * dist q.2 (W.ν 𝔭 0) + nrm p.1 * dist q.2 p.2).tendsto' p 0 (by simp)
private theorem busemann_nu_le_norm_mul {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x z : W.X) : W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 z) ≤ nrm x * nrm z := by
  simpa only [W.b_base 𝔭 x h𝔭, sub_zero, W.ν_nrm 𝔭 z h𝔭] using W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 x (W.ν 𝔭 z) (W.ν 𝔭 0)
theorem busemann_nu_smul_self {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (t : ℝ≥0) (x : W.X) : W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (t • x)) = t * nrm x ^ 2 := by
  refine le_antisymm ((W.busemann_nu_le_norm_mul h𝔭 x _).trans_eq ?_) (le_of_eq_of_le ?_ (W.inner_le_busemann 𝔭 x _ h𝔭))
  · rw [BoxCone.nrm_smul]
    ring
  · rw [BoxCone.cone_inner_smul_right, BoxCone.nrm_sq]
theorem nu_eq_of_le_busemann {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {x z : W.X} (hn : nrm x = nrm z)
    (h : nrm z ^ 2 ≤ W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 z)) : W.ν 𝔭 x = W.ν 𝔭 z := by
  have hd := W.dist_ν_sq 𝔭 x (W.ν 𝔭 z) h𝔭
  rw [W.ν_nrm 𝔭 z h𝔭, hn] at hd
  have zero : dist (W.ν 𝔭 z) (W.ν 𝔭 x) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 zero)).symm
private theorem defect_le {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x z : W.X) (t ς : ℝ≥0) :
    ς * W.cd 𝔭 z (t • x) - ς ^ 2 * (t * nrm z ^ 2 / 2) ≤ W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (t • x)) +
      W.auxiliaryFunction₃ 𝔭 (ς • z) (W.ν 𝔭 (t • x)) - W.auxiliaryFunction₃ 𝔭 (x ⊞ ς • z) (W.ν 𝔭 (t • x)) := by
  have upper := W.busemann_nu_le_norm_mul h𝔭 (x ⊞ ς • z) (t • x)
  have box : nrm (x ⊞ ς • z) ^ 2 = nrm x ^ 2 + ς ^ 2 * nrm z ^ 2 + 2 * (ς * ip x z) := by
    rw [BoxCone.nrm_sq, BoxCone.norm_box, ← BoxCone.nrm_sq, ← BoxCone.nrm_sq, BoxCone.nrm_smul, BoxCone.cone_inner_smul_right,
      mul_pow]
  have mean : nrm (x ⊞ ς • z) * nrm x ≤ nrm x ^ 2 + ς * ip x z + ς ^ 2 * nrm z ^ 2 / 2 := by
    nlinarith [sq_nonneg (nrm (x ⊞ ς • z) - nrm x)]
  have mean' := mul_le_mul_of_nonneg_left mean t.coe_nonneg
  rw [BoxCone.nrm_smul] at upper
  rw [W.busemann_nu_smul_self h𝔭, W.b_smul 𝔭 ς z _ h𝔭, cd, BoxCone.ip_smul]
  linarith
theorem sum_depth_mul_crossDefect_le {ι : Type} [Fintype ι] (𝔭 : ι → LimitPlaceIndex) (h𝔭 : ∀ a, (𝔭 a).IsAdmissiblePlace R)
    (hd : Pairwise fun a a' => (𝔭 a).Disj R (𝔭 a')) (x z : W.X) (d : ℝ)
    (h : ∀ᶠ ς : ℝ≥0 in 𝓝[>] 0, W.D x + W.D (ς • z) - W.D (x ⊞ ς • z) ≤ ς * d) (t : ι → ℝ≥0) :
    ∑ a, (𝔭 a).depth R * W.cd (𝔭 a) z (t a • x) ≤ d := by
  set C : ℝ := ∑ a, (𝔭 a).depth R * (t a * nrm z ^ 2 / 2) with hC
  have lim : Tendsto (fun ς : ℝ≥0 => d + ς * C) (𝓝[>] 0) (𝓝 d) :=
    ((by fun_prop : Continuous fun ς : ℝ≥0 => d + ς * C).tendsto' 0 d (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [h, self_mem_nhdsWithin] with ς hς pos
  have col := W.col 𝔭 (fun a => W.ν (𝔭 a) (t a • x)) x (ς • z) h𝔭 hd
  have each := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (W.defect_le (h𝔭 a) x z (t a) ς) (depth_nonneg (h𝔭 a))
  have left : ∑ a, (𝔭 a).depth R * (ς * W.cd (𝔭 a) z (t a • x) - ς ^ 2 * (t a * nrm z ^ 2 / 2)) =
      ς * ∑ a, (𝔭 a).depth R * W.cd (𝔭 a) z (t a • x) - ς ^ 2 * C := by
    rw [hC, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [left] at each
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at each
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 pos)
theorem dist_nu_of_clean {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.Clean 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 y) = dist x y := by
  have h1 := W.b_lip 𝔭 x y (W.ν 𝔭 x) (W.ν 𝔭 y) h𝔭
  have hxx := h x hx x hx
  have hxy := h x hx y hy
  have hyx := h y hy x hx
  have hyy := h y hy y hy
  unfold cd at hxx hxy hyx hyy
  have hd := BoxCone.dist_sq x y
  have hc := BoxCone.ip_comm x y
  refine le_antisymm (W.ν_lip 𝔭 x y h𝔭) ?_
  rcases (dist_nonneg : 0 ≤ dist x y).eq_or_lt with h0 | h0
  · rw [← h0]; exact dist_nonneg
  · exact le_of_mul_le_mul_left (by nlinarith) h0
theorem dist_nu_of_clean_mid {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.Clean 𝔭 S) {x y : W.X} (hx : x ∈ S) (hy : y ∈ S)
    (hm : (1 / 2 : ℝ≥0) • (x ⊞ y) ∈ S) :
    W.ν 𝔭 ((1 / 2 : ℝ≥0) • (x ⊞ y)) = Hadamard.mid (W.ν 𝔭 x) (W.ν 𝔭 y) := by
  have left := BoxCone.cn x x y
  have right := BoxCone.cn y x y
  rw [dist_self] at left
  rw [dist_self, dist_comm y x, dist_comm y] at right
  refine Hadamard.geo_unique (by norm_num) ?_ ?_
  · rw [W.dist_nu_of_clean h𝔭 h hx hm, W.dist_nu_of_clean h𝔭 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  · rw [W.dist_nu_of_clean h𝔭 h hm hy, W.dist_nu_of_clean h𝔭 h hx hy]
    exact le_of_sq_le_sq (by linarith) (by positivity)
theorem clean_of_additive {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (hd : 0 < 𝔭.depth R) {S : Set W.X}
    (h : ∀ x ∈ S, ∀ z ∈ S, ∀ t : ℝ≥0, W.D (x ⊞ t • z) = W.D x + W.D (t • z)) : W.Clean 𝔭 S := by
  intro x hx z hz
  have bound := W.sum_depth_mul_crossDefect_le (fun _ : Unit => 𝔭) (fun _ => h𝔭) Subsingleton.pairwise x z 0
    (Eventually.of_forall fun ς => by rw [h x hx z hz ς, sub_self, mul_zero]) fun _ => 1
  rw [Fintype.sum_unique, one_smul] at bound
  exact le_antisymm (nonpos_of_mul_nonpos_right bound hd) (W.crossDefect_nonneg h𝔭 z x)
private theorem ν_comb_mid {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) {S : Set W.X} (h : W.Clean 𝔭 S) {ι : Type} [Fintype ι]
    {Γ : ι → ι → ℝ} (c : FlatChart W.X ι Γ) (hc : Set.range c.comb ⊆ S) (a b : ι → ℝ≥0) :
    W.ν 𝔭 (c.comb ((1 / 2 : ℝ≥0) • (a + b))) = Hadamard.mid (W.ν 𝔭 (c.comb a)) (W.ν 𝔭 (c.comb b)) := by
  have eq : c.comb ((1 / 2 : ℝ≥0) • (a + b)) = (1 / 2 : ℝ≥0) • (c.comb a ⊞ c.comb b) := by
    rw [c.comb_smul, c.comb_add]
  rw [eq]
  exact W.dist_nu_of_clean_mid h𝔭 h (hc ⟨a, rfl⟩) (hc ⟨b, rfl⟩) (hc ⟨_, eq⟩)
theorem cancel_orth {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (y : Fin m → W.X) (S S' : Set W.X), W.Clean 𝔭 S ∧ W.Clean 𝔭 S' ∧
      (∀ l, nrm (y l) ≤ N) ∧ Pairwise (fun l l' => ip (y l) (y l') = 0) ∧
      (∃ (Γ Γ' : Option (Fin m) → Option (Fin m) → ℝ) (c : FlatChart W.X _ Γ) (c' : FlatChart W.X _ Γ'),
        Set.range c.comb ⊆ S ∧ Set.range c'.comb ⊆ S' ∧ c.comb (Pi.single none 1) = x ∧
        c'.comb (Pi.single none 1) = x' ∧
        ∀ l, c.comb (Pi.single (some l) 1) = y l ∧ c'.comb (Pi.single (some l) 1) = y l) ∧
      ∀ l, dist (W.ν 𝔭 (x ⊞ y l)) (W.ν 𝔭 (x' ⊞ y l)) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  have small : Tendsto (fun j : ℕ => √((1 / 2) ^ j * N ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, Real.sqrt_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_const (N ^ 2)).sqrt
  have lim := (small.add_const e).add small
  rw [zero_add, add_zero] at lim
  refine ge_of_tendsto' lim fun j => ?_
  obtain ⟨y, S, S', hS, hS', hN, orth, ⟨Γ, Γ', c, c', hc, hc', rfl, rfl, hy⟩, he⟩ := h (2 ^ j)
  have near := DyadicMeans.dist_mean_box_le c j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).1] using hN) (by simpa only [(hy _).1] using orth)
  have near' := DyadicMeans.dist_mean_box_le c' j (Pi.single none 1) (fun l => Pi.single (some l) 1) (N := N)
    (by simpa only [(hy _).2] using hN) (by simpa only [(hy _).2] using orth)
  have means := DyadicMeans.dist_mean_le_fin (f := fun a => W.ν 𝔭 (c.comb a)) (f' := fun a => W.ν 𝔭 (c'.comb a)) (e := e)
    (W.ν_comb_mid h𝔭 hS c hc) (W.ν_comb_mid h𝔭 hS' c' hc') j
    (fun l => Pi.single none 1 + Pi.single (some l) 1) (fun l => Pi.single none 1 + Pi.single (some l) 1)
    (by simpa only [c.comb_add, c'.comb_add, (hy _).1, (hy _).2] using he)
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add ((W.ν_lip 𝔭 _ _ h𝔭).trans near) means) ?_)
  rw [dist_comm]
  exact (W.ν_lip 𝔭 _ _ h𝔭).trans near'
theorem dist_nu_box_sq_le {𝔭 : LimitPlaceIndex} (h𝔭 : 𝔭.IsAdmissiblePlace R) (x' x'' ω : W.X) (h : ip x' ω ≤ ip x'' ω) :
    dist (W.ν 𝔭 (x' ⊞ ω)) (W.ν 𝔭 (x'' ⊞ ω)) ^ 2 ≤ 8 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') * nrm ω +
      4 * dist (W.ν 𝔭 x') (W.ν 𝔭 x'') ^ 2 + 8 * W.cd 𝔭 ω x' := by
  set p := W.ν 𝔭 x' with hp
  set q' := W.ν 𝔭 (x' ⊞ ω) with hq'
  set q'' := W.ν 𝔭 (x'' ⊞ ω) with hq''
  set δ := dist p (W.ν 𝔭 x'') with hδ
  have δ0 : 0 ≤ δ := dist_nonneg
  have near' : dist p q' ≤ nrm ω + δ := by
    linarith [W.ν_lip 𝔭 x' (x' ⊞ ω) h𝔭, BoxCone.dist_box_le x' ω]
  have near'' : dist p q'' ≤ nrm ω + δ := by
    linarith [W.ν_lip 𝔭 x'' (x'' ⊞ ω) h𝔭, BoxCone.dist_box_le x'' ω, dist_triangle p (W.ν 𝔭 x'') q'']
  have low : ∀ x, ip x ω + nrm ω ^ 2 ≤ W.auxiliaryFunction₃ 𝔭 ω (W.ν 𝔭 (x ⊞ ω)) := fun x => by
    rw [BoxCone.nrm_sq, BoxCone.ip_comm]
    exact (BoxCone.inner_add_le_box ω x ω).trans (W.inner_le_busemann 𝔭 ω _ h𝔭)
  have atMid : ip x' ω + nrm ω ^ 2 ≤ W.auxiliaryFunction₃ 𝔭 ω (Hadamard.mid q' q'') := by
    refine le_trans ?_ (W.b_concave 𝔭 ω h𝔭 q' q'' (1 / 2) (by norm_num))
    linarith [low x', low x'']
  have far : nrm ω ^ 2 - dist p (Hadamard.mid q' q'') ^ 2 ≤ 2 * W.cd 𝔭 ω x' := by
    have lip := W.lipschitz_busemann_sub_le_norm_mul_dist h𝔭 ω (Hadamard.mid q' q'') p
    rw [dist_comm _ p] at lip
    rw [cd, ← hp]
    nlinarith [sq_nonneg (nrm ω - dist p (Hadamard.mid q' q''))]
  have cn := Hadamard.dist_midpoint_sq_le₂ q' q'' p
  have sq' := pow_le_pow_left₀ dist_nonneg near' 2
  have sq'' := pow_le_pow_left₀ dist_nonneg near'' 2
  linarith

end LimData

end AbcFoundations.Heights
