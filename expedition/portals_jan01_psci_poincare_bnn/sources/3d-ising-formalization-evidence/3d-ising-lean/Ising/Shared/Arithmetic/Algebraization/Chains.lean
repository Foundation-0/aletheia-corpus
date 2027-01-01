import Ising.Shared.Arithmetic.Algebraization.Sheets
import Ising.Shared.Arithmetic.Algebraization.ChainsAux

/-!
# Proposition 9.3, Stage C: chains of root discs (Step 2 of Route P, replacing Lemma 9.1)

Locked statements. A root disc `(c, r, y)` (`artAlgSheet`) moves to `(c', r', y')`
(`artAlgMove`) when `‖c - c'‖ ≤ min r r' / 4` and `y = y'` on the overlap; the roots of `P_z`
reachable from a base disc `s₀` are the values at `z` of root discs CENTRED at `z` reached by
finitely many moves (`artAlgReach`). Centring is essential (referee, Repair 4): concentric
moves `(z, r, y) → (z, r', y)` are always legal, which makes the reachable set locally
constant.

* `artAlg_reach_local` (local constancy): near a good point `z₀`, with the local roots
  `y_i` of `artAlg_local_roots` on `ball z₀ δ`, the reachable roots at `z` are `y_i(z)`,
  `i ∈ I`, for a fixed index set `I`. Plan: for `‖z - z₀‖ < δ/10` the moves
  `(z, r, y) → (z, δ/2, y_i) → (z₀, δ/2, y_i)` and back are legal
  (`artAlg_root_eventuallyEq` plus the identity theorem on the convex overlap).
* `artAlg_reach_meromorphic`: the elementary symmetric functions of the reachable roots are
  meromorphic on `ℂ`. Plan: they are holomorphic on the good set, which is connected (the bad
  set is closed, discrete, hence countable: `Set.Countable.isPathConnected_compl_of_one_lt_rank`),
  so the number `k` of reachable roots is constant; at a bad point `σ` the roots grow at most
  like `‖z - σ‖^{-b}` (`artAlg_pole_clearing` centred at `σ`), so `(z - σ)^N e_i` is bounded
  and removable (`Complex.differentiableOn_update_limUnder_of_bddAbove`).
* `artAlg_reach_all`: every root of every `P_z` (`z` good) is reachable from a base disc of
  the germ `F`. Plan: `Q = Π_{reachable} (Y - y)` has meromorphic coefficients and
  `Q_z(F(z)) = 0` near the base point, hence on a punctured neighbourhood of `0` (by the
  identity theorem for meromorphic functions on the connected disc where `F` is analytic);
  minimality
  (`artAlgMinRel`) gives `deg Q ≥ n`, so all `n` roots are reachable.

The Stage S facts used are `artAlg_local_roots`, `artAlg_root_eventuallyEq` and
`artAlg_pole_clearing`; the auxiliary lemmas that do not depend on Stage S are in
`ArtAlgChainsAux.lean`.
-/

noncomputable section

open Filter Topology
open scoped Polynomial

namespace Ising3D

/-! ## Moves -/

/-- **Concentric move.** Two root discs `(c, r, y)` and `(c, r', y')` with the same centre and
`y(c) = y'(c)` are related by a move: `y = y'` near `c` (`artAlg_root_eventuallyEq`, `c` is
good), hence on the convex overlap `ball c r ∩ ball c r'` by the identity theorem. -/
theorem artAlgC_move_concentric {n : ℕ} (a : Fin n → ℂ → ℂ) {c : ℂ} {r r' : ℝ}
    {y y' : ℂ → ℂ} (hs : artAlgSheet a c r y) (hs' : artAlgSheet a c r' y') (h : y c = y' c) :
    artAlgMove a (c, r, y) (c, r', y') := by
  have hc : c ∈ Metric.closedBall c r := Metric.mem_closedBall_self hs.1.le
  have hc' : c ∈ Metric.closedBall c r' := Metric.mem_closedBall_self hs'.1.le
  refine ⟨hs, hs', ?_, ?_⟩
  · simp only [sub_self, norm_zero]
    exact div_nonneg (le_min hs.1.le hs'.1.le) (by norm_num)
  · have hev : y =ᶠ[𝓝 c] y' := artAlg_root_eventuallyEq a (hs.2.1 c hc)
      (hs.2.2.1 c hc).continuousAt (hs'.2.2.1 c hc').continuousAt
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds c hs.1) hs.2.2.2)
      (Filter.mem_of_superset (Metric.closedBall_mem_nhds c hs'.1) hs'.2.2.2) h
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (hs.2.2.1.mono (Set.inter_subset_left.trans Metric.ball_subset_closedBall))
      (hs'.2.2.1.mono (Set.inter_subset_right.trans Metric.ball_subset_closedBall))
      ((convex_ball c r).inter (convex_ball c r')).isPreconnected
      ⟨Metric.mem_ball_self hs.1, Metric.mem_ball_self hs'.1⟩ hev

/-- A move between two root discs carrying the same function, with centres within a quarter
of the smaller radius. -/
theorem artAlgC_move_same {n : ℕ} (a : Fin n → ℂ → ℂ) {c c' : ℂ} {r r' : ℝ} {y : ℂ → ℂ}
    (hs : artAlgSheet a c r y) (hs' : artAlgSheet a c' r' y) (h : ‖c - c'‖ ≤ min r r' / 4) :
    artAlgMove a (c, r, y) (c', r', y) :=
  ⟨hs, hs', h, fun _ _ ↦ rfl⟩

/-- A root disc restricts to every closed disc of positive radius inside it. -/
theorem artAlgC_sheet_mono {n : ℕ} (a : Fin n → ℂ → ℂ) {c c' : ℂ} {r r' : ℝ} {y : ℂ → ℂ}
    (hs : artAlgSheet a c r y) (hr' : 0 < r')
    (hsub : Metric.closedBall c' r' ⊆ Metric.closedBall c r) : artAlgSheet a c' r' y :=
  ⟨hr', fun z hz ↦ hs.2.1 z (hsub hz), hs.2.2.1.mono hsub, fun z hz ↦ hs.2.2.2 z (hsub hz)⟩

/-- Root discs from local roots: if the `y_i` are holomorphic on `ball z₀ δ`, all points of that
disc are good and the `y_i(z)` are the roots of `P_z` there, then `(c, ρ, y_i)` is a root disc
whenever `ρ > 0` and `ρ + dist c z₀ < δ`. -/
theorem artAlgC_sheet_of_local {n : ℕ} (a : Fin n → ℂ → ℂ) {z₀ : ℂ} {δ : ℝ}
    {y : Fin n → ℂ → ℂ} (hy : ∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball z₀ δ))
    (hroots : ∀ z ∈ Metric.ball z₀ δ, z ∉ artAlgBad a ∧
      (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val)
    {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hc : ρ + dist c z₀ < δ) (i : Fin n) :
    artAlgSheet a c ρ (y i) := by
  have hsub := Metric.closedBall_subset_ball' hc
  refine ⟨hρ, fun z hz ↦ (hroots z (hsub hz)).1, (hy i).mono hsub, fun z hz ↦ ?_⟩
  rw [← Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero, (hroots z (hsub hz)).2]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)

/-! ## Local constancy -/

/-- **Local constancy of the reachable roots.** Near a good point `z₀` there are a disc
`ball z₀ δ` of good points, `n` holomorphic functions `y_i` giving all roots of `P_z` there, and
an index set `I` such that the roots reachable from `s₀` at every `z` in the disc are exactly
the `y_i(z)` with `i ∈ I`. -/
theorem artAlg_reach_local {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ)) {z₀ : ℂ}
    (hz₀ : z₀ ∉ artAlgBad a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (y : Fin n → ℂ → ℂ) (I : Finset (Fin n)),
      (∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball z₀ δ)) ∧
      ∀ z ∈ Metric.ball z₀ δ, z ∉ artAlgBad a ∧
        (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val ∧
        ∀ w, w ∈ artAlgReach a s₀ z ↔ ∃ i ∈ I, y i z = w := by
  classical
  obtain ⟨δ₀, hδ₀, y, hy, hroots⟩ := artAlg_local_roots a hz₀
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ y i z₀ ∈ artAlgReach a s₀ z₀
  have hS₀ : ∀ i, artAlgSheet a z₀ (δ₀ / 2) (y i) := fun i ↦
    artAlgC_sheet_of_local a hy hroots (by positivity) (by rw [dist_self]; linarith) i
  refine ⟨δ₀ / 10, by positivity, y, I,
    fun i ↦ (hy i).mono (Metric.ball_subset_ball (by linarith)), fun z hz ↦ ?_⟩
  have hd : dist z z₀ < δ₀ / 10 := hz
  obtain ⟨hgood, hR⟩ := hroots z (Metric.ball_subset_ball (by linarith) hz)
  have hS : ∀ i, artAlgSheet a z (δ₀ / 2) (y i) := fun i ↦
    artAlgC_sheet_of_local a hy hroots (by positivity) (by linarith) i
  have hmv : ∀ i, artAlgMove a (z, δ₀ / 2, y i) (z₀, δ₀ / 2, y i) := fun i ↦
    artAlgC_move_same a (hS i) (hS₀ i) (by rw [← dist_eq_norm, min_self]; linarith)
  refine ⟨hgood, hR, fun w ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨r, y', hs', rfl, hch⟩
    have hmem : y' z ∈ (artAlgPoly a z).roots :=
      (Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).2
        (hs'.2.2.2 z (Metric.mem_closedBall_self hs'.1.le))
    rw [hR] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hmem
    refine ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, δ₀ / 2, y i, hS₀ i, rfl, ?_⟩, hi⟩
    exact (hch.tail (artAlgC_move_concentric a hs' (hS i) hi.symm)).tail (hmv i)
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨r, y', hs', hy', hch⟩ := (Finset.mem_filter.1 hi).2
    exact ⟨δ₀ / 2, y i, hS i, rfl,
      (hch.tail (artAlgC_move_concentric a hs' (hS₀ i) hy')).tail (artAlgMove_symm a (hmv i))⟩

/-- **Local form of the reachable set.** Near a good point `z₀`, on a disc `ball z₀ δ` of good
points, the reachable roots at `z` are the values `y_i(z)`, `i ∈ I`, of root functions
holomorphic on the disc, and `i ↦ y_i(z)` is injective (the roots of `P_z` are simple). -/
theorem artAlgC_reachFinset_local {n : ℕ} (a : Fin n → ℂ → ℂ) (s₀ : ℂ × ℝ × (ℂ → ℂ))
    {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (y : Fin n → ℂ → ℂ) (I : Finset (Fin n)),
      (∀ i, AnalyticOnNhd ℂ (y i) (Metric.ball z₀ δ)) ∧
      ∀ z ∈ Metric.ball z₀ δ, z ∉ artAlgBad a ∧ Function.Injective (fun i ↦ y i z) ∧
        artAlgC_reachFinset a s₀ z = I.image (fun i ↦ y i z) := by
  classical
  obtain ⟨δ, hδ, y, I, hy, h⟩ := artAlg_reach_local a s₀ hz₀
  refine ⟨δ, hδ, y, I, hy, fun z hz ↦ ?_⟩
  obtain ⟨hgood, hR, hreach⟩ := h z hz
  have hnd := ((artAlgC_good_iff a).1 hgood).2
  rw [hR] at hnd
  refine ⟨hgood, fun i j hij ↦ Multiset.inj_on_of_nodup_map hnd i (Finset.mem_univ_val i) j
    (Finset.mem_univ_val j) hij, ?_⟩
  ext w
  rw [artAlgC_mem_reachFinset, hreach, Finset.mem_image]

/-! ## Meromorphy of the symmetric functions -/

/-- **The coefficients at a bad point.** If the number of reachable roots is `k` at every good
point and the coefficient `e_i = artAlgC_reachCoeff a s₀ i` is analytic at every good point,
then `e_i` is meromorphic at every `σ`: by `artAlg_pole_clearing` centred at `σ` the roots obey
`‖(z - σ)^b y‖ ≤ 2B` near `σ`, so `‖(z - σ)^{bk} e_i(z)‖ ≤ (1 + 2B)^k` on a punctured
neighbourhood of `σ` (`artAlgC_norm_coeff_prod_le`), and the singularity is removable. -/
theorem artAlgC_reachCoeff_meromorphicAt {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a)
    (s₀ : ℂ × ℝ × (ℂ → ℂ)) {k : ℕ}
    (hcard : ∀ z, z ∉ artAlgBad a → (artAlgC_reachFinset a s₀ z).card = k) (i : ℕ)
    (han : ∀ x, x ∉ artAlgBad a → AnalyticAt ℂ (artAlgC_reachCoeff a s₀ i) x) (σ : ℂ) :
    MeromorphicAt (artAlgC_reachCoeff a s₀ i) σ := by
  obtain ⟨b, Q, hQ, B, hB⟩ := artAlg_pole_clearing a ha σ 1
  have hQev : ∀ᶠ z in 𝓝 σ, 1 / 2 ≤ ‖Q.eval z‖ := by
    have ht := Q.continuous.tendsto σ
    rw [hQ] at ht
    filter_upwards [ht.eventually (Metric.ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))]
      with z hz
    rw [dist_eq_norm] at hz
    have h1 : ‖(1 : ℂ)‖ ≤ ‖Q.eval z‖ + ‖Q.eval z - 1‖ := by
      calc ‖(1 : ℂ)‖ = ‖Q.eval z - (Q.eval z - 1)‖ := by ring_nf
        _ ≤ ‖Q.eval z‖ + ‖Q.eval z - 1‖ := norm_sub_le _ _
    rw [norm_one] at h1
    linarith
  refine artAlgC_meromorphicAt_of_bound (N := b * k) (C := (1 + 2 * B) ^ k) ?_ ?_
  · filter_upwards [hbad σ] with z hz using han z hz
  · filter_upwards [hbad σ,
      nhdsWithin_le_nhds (hQev.and (Metric.closedBall_mem_nhds σ one_pos))] with z hz hzQ
    obtain ⟨hQz, hzσ⟩ := hzQ
    have hzσ' : ‖z - σ‖ ≤ 1 := by rwa [← dist_eq_norm]
    have ht : ‖(z - σ) ^ b‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hzσ'
    have hM : ∀ w ∈ artAlgC_reachFinset a s₀ z, ‖(z - σ) ^ b * w‖ ≤ 2 * B := by
      intro w hw
      have hle := hB z hzσ hz w (artAlgC_reach_isRoot a s₀ ((artAlgC_mem_reachFinset a s₀).1 hw))
      rw [mul_right_comm, norm_mul] at hle
      nlinarith [norm_nonneg ((z - σ) ^ b * w)]
    have hbd := artAlgC_norm_coeff_prod_le (artAlgC_reachFinset a s₀ z) ht hM i
    rw [hcard z hz, ← pow_mul] at hbd
    exact hbd

/-- **Meromorphy of the symmetric functions of the reachable roots.** If the coefficients are
meromorphic on `ℂ` and the bad set has no accumulation point, there are `k` functions `e_i`
meromorphic on `ℂ` such that at every good `z` the monic polynomial `Yᵏ + Σ e_i(z) Yⁱ` has
simple roots, and these are exactly the roots of `P_z` reachable from `s₀`. -/
theorem artAlg_reach_meromorphic {n : ℕ} (a : Fin n → ℂ → ℂ)
    (ha : ∀ j, MeromorphicOn (a j) Set.univ) (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a)
    (s₀ : ℂ × ℝ × (ℂ → ℂ)) :
    ∃ (k : ℕ) (e : Fin k → ℂ → ℂ), (∀ i, MeromorphicOn (e i) Set.univ) ∧
      ∀ z, z ∉ artAlgBad a → (artAlgPoly e z).roots.Nodup ∧
        ∀ w, w ∈ (artAlgPoly e z).roots ↔ w ∈ artAlgReach a s₀ z := by
  classical
  by_cases hU : ∃ z₁, z₁ ∉ artAlgBad a
  swap
  · exact ⟨0, Fin.elim0, fun i ↦ i.elim0, fun z hz ↦ (hU ⟨z, hz⟩).elim⟩
  obtain ⟨z₁, hz₁⟩ := hU
  -- the number of reachable roots is locally constant, hence constant on the connected good set
  have hcard : ∀ z, z ∉ artAlgBad a →
      (artAlgC_reachFinset a s₀ z).card = (artAlgC_reachFinset a s₀ z₁).card := by
    intro z hz
    refine (artAlgC_isPreconnected_compl hbad).constant (Y := ℕ)
      (f := fun z ↦ (artAlgC_reachFinset a s₀ z).card) (fun x hx ↦ ?_) hz hz₁
    obtain ⟨δ, hδ, y, I, -, h⟩ := artAlgC_reachFinset_local a s₀ hx
    have hev : (fun _ ↦ I.card) =ᶠ[𝓝 x] fun z ↦ (artAlgC_reachFinset a s₀ z).card := by
      filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
      obtain ⟨-, hinj, heq⟩ := h z hz
      rw [heq, Finset.card_image_of_injective _ hinj]
    exact (continuousAt_const.congr hev).continuousWithinAt
  set k := (artAlgC_reachFinset a s₀ z₁).card
  -- the coefficients are analytic at the good points
  have han : ∀ (i : ℕ) (x : ℂ), x ∉ artAlgBad a → AnalyticAt ℂ (artAlgC_reachCoeff a s₀ i) x := by
    intro i x hx
    obtain ⟨δ, hδ, y, I, hy, h⟩ := artAlgC_reachFinset_local a s₀ hx
    refine (artAlgC_analyticAt_coeff_prod I y
      (fun j _ ↦ hy j x (Metric.mem_ball_self hδ)) i).congr ?_
    filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
    obtain ⟨-, hinj, heq⟩ := h z hz
    simp only [artAlgC_reachCoeff, heq]
    rw [Finset.prod_image fun j _ l _ hjl ↦ hinj hjl]
  refine ⟨k, fun i ↦ artAlgC_reachCoeff a s₀ i, fun i x _ ↦ ?_, fun z hz ↦ ?_⟩
  · exact artAlgC_reachCoeff_meromorphicAt a ha hbad s₀ hcard i (han i) x
  · obtain ⟨hm, hd⟩ := artAlgC_prod_monic (artAlgC_reachFinset a s₀ z)
    rw [artAlgC_poly_eq _ z hm (hd.trans (hcard z hz)) fun i ↦ rfl,
      Polynomial.roots_prod_X_sub_C]
    exact ⟨(artAlgC_reachFinset a s₀ z).nodup,
      fun w ↦ by rw [Finset.mem_val]; exact artAlgC_mem_reachFinset a s₀⟩

/-! ## Every root is reachable -/

/-- **Every root is reachable.** Let `n, a` be a monic minimal relation of `F`, with discrete
bad set, `F` analytic on `ball 0 r₀`, and `(z₁, δ, F)` a root disc with `z₁ ∈ ball 0 r₀`. Then
at every good `z` every root of `P_z` is reachable from `(z₁, δ, F)`. -/
theorem artAlg_reach_all {n : ℕ} (a : Fin n → ℂ → ℂ) {F : ℂ → ℂ} (hrel : artAlgMinRel F n a)
    (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) {r₀ : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r₀)) {z₁ : ℂ} (hz₁ : z₁ ∈ Metric.ball (0 : ℂ) r₀)
    {δ : ℝ} (hs₀ : artAlgSheet a z₁ δ F) :
    ∀ z, z ∉ artAlgBad a → ∀ w, (artAlgPoly a z).IsRoot w → w ∈ artAlgReach a (z₁, δ, F) z := by
  classical
  obtain ⟨k, e, he, hroots⟩ := artAlg_reach_meromorphic a hrel.1 hbad (z₁, δ, F)
  have hδ := hs₀.1
  have hr₀ : 0 < r₀ := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hz₁)
  -- near `z₁`, `F(z)` is reachable, hence a root of `Q_z`
  have hnear : ∀ z ∈ Metric.ball z₁ (δ / 8), (artAlgPoly e z).IsRoot (F z) := by
    intro z hz
    have hzd : dist z z₁ < δ / 8 := hz
    have hsz : artAlgSheet a z (δ / 2) F := artAlgC_sheet_mono a hs₀ (by positivity)
      (Metric.closedBall_subset_closedBall' (by linarith))
    have hgood : z ∉ artAlgBad a := hs₀.2.1 z (Metric.mem_closedBall.2 (by linarith))
    have hreach : F z ∈ artAlgReach a (z₁, δ, F) z :=
      ⟨δ / 2, F, hsz, rfl, Relation.ReflTransGen.single (artAlgC_move_same a hs₀ hsz
        (by rw [← dist_eq_norm, dist_comm, min_eq_right (by linarith)]; linarith))⟩
    exact (Polynomial.mem_roots (artAlgPoly_monic e z).ne_zero).1
      (((hroots z hgood).2 (F z)).2 hreach)
  -- `g(z) = Q_z(F(z))` is meromorphic on `ball 0 r₀` and vanishes near `z₁`, hence near `0`
  have hg : MeromorphicOn (fun z ↦ (artAlgPoly e z).eval (F z)) (Metric.ball 0 r₀) := by
    intro x hx
    have hFx := (hF x hx).meromorphicAt
    simp only [artAlgPoly_eval]
    exact (hFx.fun_pow k).fun_add
      (MeromorphicAt.fun_sum fun j _ ↦ (he j x trivial).fun_mul (hFx.fun_pow j))
  have htop₁ : meromorphicOrderAt (fun z ↦ (artAlgPoly e z).eval (F z)) z₁ = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₁ (by positivity : 0 < δ / 8))]
      with z hz using hnear z hz
  have htop₀ := hg.meromorphicOrderAt_eq_top_of_isPreconnected
    (convex_ball 0 r₀).isPreconnected hz₁ (Metric.mem_ball_self hr₀) htop₁
  rw [meromorphicOrderAt_eq_top_iff] at htop₀
  -- minimality: `deg Q ≥ n`
  have hkn : n ≤ k := by
    by_contra hlt
    exact hrel.2.2 k (not_le.1 hlt) e he htop₀
  -- counting: the reachable roots at `z` are `k ≥ n` distinct roots of `P_z`
  intro z hz w hw
  have hnd := ((artAlgC_good_iff a).1 hz).2
  obtain ⟨hndQ, hiff⟩ := hroots z hz
  have hsub : (artAlgPoly e z).roots.toFinset ⊆ (artAlgPoly a z).roots.toFinset := by
    intro v hv
    rw [Multiset.mem_toFinset] at hv ⊢
    exact (Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).2
      (artAlgC_reach_isRoot a _ ((hiff v).1 hv))
  have hcardle :
      (artAlgPoly a z).roots.toFinset.card ≤ (artAlgPoly e z).roots.toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup hnd, Multiset.toFinset_card_of_nodup hndQ,
      artAlgPoly_card_roots, artAlgPoly_card_roots]
    exact hkn
  have hw' : w ∈ (artAlgPoly a z).roots.toFinset :=
    Multiset.mem_toFinset.2 ((Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).2 hw)
  rw [← Finset.eq_of_subset_of_card_le hsub hcardle, Multiset.mem_toFinset] at hw'
  exact (hiff w).1 hw'

end Ising3D
