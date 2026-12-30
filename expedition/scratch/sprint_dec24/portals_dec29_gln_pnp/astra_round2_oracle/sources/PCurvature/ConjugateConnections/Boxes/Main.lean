import PCurvature.ConjugateConnections.Boxes.Atlas
import PCurvature.ConjugateConnections.Boxes.RungeApproximation
import PCurvature.Hull.Use.Main

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {F μ κ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] [Fintype κ]

open Boxes Metric in
theorem exists_body (e : F →+* ℂ) {q : ℂ[X]} {α : ℂ} (h0 : q.eval 0 ≠ 0) (hα : q.eval α ≠ 0) {c : ℂ → ℂ → Matrix μ μ F}
    {Y : (F ≃ₐ[ℚ] F) → ℂ → ℂ → Matrix μ μ ℂ} (hY : ∀ τ, Realises q (conj e τ c) (Y τ)) (b : Matrix μ κ F) {η : ℝ} (hη : 0 < η) (w : ℕ) (L : ℝ) :
    ∃ S : (F ≃ₐ[ℚ] F) × ℕ → Set (μ → ℂ[X]), Hull.Boxed₁ (.conj e) S ∧ ∀ τ, ∀ᶠ N : ℕ in atTop,
      let row (h : μ → ℂ[X]) := (fun i => (h i : ℂ⟦X⟧)) ᵥ* expansion (Y τ 0) 0
      let jet (h : μ → ℂ[X]) := (fun i => ((taylor α (h i) : ℂ[X]) : ℂ⟦X⟧)) ᵥ* (expansion (Y τ α) α * b.map fun x => PowerSeries.C (e (τ x)))
      (∀ h, (∀ i, Size N (exp (-N)) (h i)) → (∀ j, PowerSeries.X ^ N ∣ jet h j) →
        ∃ f ∈ S (τ, N), ∀ j, Close (exp (-L * N)) (w * N) (f j) (row h j)) ∧
      ∃ n : ℕ, n ≤ η * N ∧ ∀ f ∈ S (τ, N), ∃ h : μ → ℂ[X], (∀ i, (h i).natDegree ≤ (1 + η) * N) ∧
        (∀ j, Close (exp (-L * N)) (w * N) (f j) (((q : ℂ⟦X⟧) ^ n)⁻¹ * row h j)) ∧ ∀ j, Close (exp (-L * N)) (N - n) (jet h j) 0 := by
  classical
  obtain ⟨R, m, A, regular⟩ := exists_atlas hY
  let o : {a // q.eval a ≠ 0} := ⟨0, h0⟩
  let p : {a // q.eval a ≠ 0} := ⟨α, hα⟩
  obtain ⟨δ, δ0, order⟩ := exists_order hη q.natDegree
  obtain ⟨Q, hQ⟩ := exists_pow_le (isCompact_closedBall α (R p)) q.continuousOn
  obtain ⟨t, t0, ht, atα⟩ := exists_radius (A.pos p) δ0 (Q + log (‖α‖ + 2) + log 2 + 4) L
  let U (a : {a // q.eval a ≠ 0}) := ball a.1 (4⁻¹ * R a)
  have inner (a : {a // q.eval a ≠ 0}) {t : ℝ} (ht : t ≤ 1 / 8) : closedBall a.1 (t * R a) ⊆ U a := closedBall_subset_ball (by nlinarith [A.pos a])
  have middle a : U a ⊆ ball a.1 (R a) := ball_subset_ball (by linarith [A.pos a])
  have outer a : U a ⊆ closedBall a.1 (R a) := (middle a).trans ball_subset_closedBall
  obtain ⟨d, at0, hd⟩ := ((close_zero (mul_pos (by norm_num) (A.pos o)) (fun x hx => regular o x (outer o (inner o le_rfl hx))) w L).and
    (eventually_le_atBot (Q + (log (‖α‖ + 2) + 1 + log (2 * t) + 1 + 1)))).exists
  obtain ⟨K, d', compact, hK, scalar⟩ := exists_compact q ((isCompact_closedBall 0 (R o)).union (isCompact_closedBall α (R p)))
    (fun x hx => hx.elim (regular o x) (regular p x)) δ0 3 (d - 1)
  obtain ⟨s, ho, hp, cover⟩ : ∃ s : Finset _, o ∈ s ∧ p ∈ s ∧ K ⊆ ⋃ i : s, U i := by
    obtain ⟨s, hs⟩ := compact.elim_finite_subcover U (fun _ => isOpen_ball) fun x hx =>
      Set.mem_iUnion.2 ⟨⟨x, hK x hx⟩, mem_ball_self (mul_pos (by norm_num) (A.pos _))⟩
    refine ⟨insert o (insert p s), by simp, by simp, fun x hx => ?_⟩
    obtain ⟨i, hi, h⟩ := Set.mem_iUnion₂.1 (hs hx)
    exact Set.mem_iUnion.2 ⟨⟨i, by simp [hi]⟩, h⟩
  obtain ⟨S, boxed, hS⟩ := A.exists_rows s ⟨p, hp⟩ b t0 (by linarith) (d' - 1) w
  refine ⟨_, boxed.comp (⟨o, ho⟩, ·), fun τ => ?_⟩
  have hb x hx := analytic_mul_const (A.analytic τ p x hx) (b.map fun y => e (τ y))
  have inv i x hx := analytic_inv (A.analytic τ i x hx) (A.det τ i x hx)
  filter_upwards [hS τ, order, scalar s (U ·) (fun _ => isOpen_ball) cover, vecMul_le (A.analytic τ o), vecMul_le hb,
    eventually_all.2 fun i : s => vecMul_le (inv i), const_le 2] with N hS ⟨n, le, ge, hn⟩ scalar le0 leα leInv two
  intro row jet
  have hrow h j : row h j = seriesAt (fun x => ((fun k => (h k).eval x) ᵥ* Y τ 0 x) j) 0 := by simp [seriesAt_row h (hY τ 0 h0).1, row]
  have hjet h j : jet h j = seriesAt (fun x => ((fun k => (h k).eval x) ᵥ* (Y τ α x * b.map fun y => e (τ y))) j) α := by
    rw [seriesAt_row h (analytic_mul_const (hY τ α hα).1 _), expansion_mul_const (hY τ α hα).1]; rfl
  simp only [hrow, hjet]
  refine ⟨fun h size dvd => ?_, n, le_trans (le_mul_of_one_le_left n.cast_nonneg (by simp)) hn, ?_⟩
  · obtain ⟨l, hl, mem⟩ := hS.1 h size dvd
    exact ⟨_, ⟨_, mem, rfl⟩, fun j k hk => by simp [part, o, PowerSeries.coeff_trunc, hk.trans_le hl, exp_nonneg]⟩
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨near, tiny⟩ := hS.2 f hf
  let g (i : s) x := (fun k => (f (i, k)).eval x) ᵥ* (Y τ i x)⁻¹
  have back (i : s) x (hx : x ∈ U i) : g i x ᵥ* Y τ i x = fun k => (f (i, k)).eval x := by
    rw [vecMul_vecMul, nonsing_inv_mul _ (A.det τ i x (outer i hx)).isUnit, vecMul_one]
  have agree k : Agree (fun i : s => U i) (g · · k) (exp (d' * N)) := by
    refine ⟨fun i x hx => analytic_row _ (inv i x (outer i hx)) k, fun i j x hi hj => ?_⟩
    have := leInv i x (outer i hi) _ _ ((near i x (ball_subset_closedBall hi)).2 j (ball_subset_closedBall hj)) k
    beta_reduce at this
    rwa [sub_add_cancel, sub_vecMul, ← back j x hj, vecMul_vecMul (g j x), ← A.trans τ i j x (middle i hi) (middle j hj), vecMul_vecMul (g j x),
      mul_nonsing_inv _ (A.det τ i x (outer i hi)).isUnit, vecMul_one] at this
  choose h deg hh using fun k => scalar n le ge _ (agree k) fun i x hx =>
    (leInv i x (outer i hx) _ _ (near i x (ball_subset_closedBall hx)).1 k).trans <| by
      have : log (‖i.1.1‖ + 2) ≤ log (‖x‖ + 3) :=
        log_le_log (by positivity) (by linarith [norm_le_of_mem_closedBall (mem_closedBall_comm.1 (outer i hx)), A.le_one i])
      gcongr exp (?_ * _)
      linarith
  refine ⟨h, fun k => ?_, fun j => at0 N n le _ _ (fun x hx => analytic_row h (A.analytic τ o x (outer o (inner o le_rfl hx))) j) fun x hx => ?_,
    fun j => atα N n ge α _ (fun x hx => analytic_row h (hb x (outer p (inner p ht hx))) j) fun x hx => ?_⟩
  · grw [deg k]; push_cast; linarith
  · have mem := inner o le_rfl hx
    have := le0 x (outer o mem) (q.eval x ^ n • g ⟨o, ho⟩ x - fun k => (h k).eval x) _ (hh · ⟨o, ho⟩ x mem (.inl (outer o mem))) j
    rwa [sub_add_cancel, sub_vecMul, smul_vecMul, back ⟨o, ho⟩ x mem] at this
  · have mem := inner p ht hx
    have := leα x (outer p mem) (q.eval x ^ n • g ⟨p, hp⟩ x - fun k => (h k).eval x) _ (hh · ⟨p, hp⟩ x mem (.inr (outer p mem))) j
    grw [sub_add_cancel, sub_vecMul, smul_vecMul, ← vecMul_vecMul (g _ x), back ⟨p, hp⟩ x mem, hd] at this
    refine (norm_le_insert _ _).trans ((add_le_add (norm_mul_le_exp (hQ x (outer p mem) N n le) (tiny x hx j)) this).trans ?_)
    grw [← two_mul, two, log_mul two_ne_zero t0.ne']
    exact le_of_eq (by simp only [p]; ring_nf)

end PCurvatureTheory.Conjugate
