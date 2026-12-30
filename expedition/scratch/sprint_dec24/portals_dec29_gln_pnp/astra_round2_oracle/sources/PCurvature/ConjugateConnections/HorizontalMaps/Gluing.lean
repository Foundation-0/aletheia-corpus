import PCurvature.ConjugateConnections.HorizontalMaps.SmallWronskian
import PCurvature.DifferentialEquations.Main

noncomputable section
namespace PCurvatureTheory.Conjugate.Horizontal
open Filter Topology Metric Polynomial

variable {ι V : Type*} {N : ι → ℕ} {L : ι → ℝ} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Δ : ι → ℂ[X]} {a : ℂ} {B Y G : ℂ → V →L[ℂ] V} {P R S : ι → ℂ → V}

def Solves (B : ℂ → V →L[ℂ] V) (a : ℂ) (R : ι → ℂ → V) : Prop := ∀ᶠ z in 𝓝 a, ∀ n, HasDerivAt (R n) (B z (R n z)) z

structure Frame (B : ℂ → V →L[ℂ] V) (a : ℂ) (Y G : ℂ → V →L[ℂ] V) : Prop where
  one : Y a = 1 ∧ G a = 1
  inv : ∀ᶠ z in 𝓝 a, ∀ v, Y z (G z v) = v ∧ G z (Y z v) = v
  deriv : ∀ᶠ z in 𝓝 a, HasDerivAt Y (B z * Y z) z
  deriv_inv : ∀ᶠ z in 𝓝 a, HasDerivAt G (-(G z * B z)) z

theorem exists_frame (hB : AnalyticAt ℂ B a) : ∃ Y G, Frame B a Y G := by
  obtain ⟨r, hr, h⟩ := hB.exists_ball_analyticOnNhd
  obtain ⟨Y, h1, hY⟩ := exists_solution isOpen_ball (convex_ball a r) h.differentiableOn (mem_ball_self hr)
  refine ⟨Y, Ring.inverse ∘ Y, by simp [h1], ?_, ?_, ?_⟩ <;> filter_upwards [ball_mem_nhds a hr] with z hz
  · exact fun v => ⟨congr($(Ring.mul_inverse_cancel _ (hY z hz).1) v), congr($(Ring.inverse_mul_cancel _ (hY z hz).1) v)⟩
  · exact (hY z hz).2
  · obtain ⟨⟨u, hu⟩, h⟩ := hY z hz
    exact ((hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq z h hu).congr_deriv (by simp [← hu, mul_assoc])

theorem Frame.solves (h : Frame B a Y G) (c : ι → V) : Solves B a fun n z => Y z (c n) :=
  h.deriv.mono fun z hz n => by simpa using hz.clm_apply (hasDerivAt_const z (c n))

theorem Frame.eq (h : Frame B a Y G) (hR : Solves B a R) : ∀ᶠ z in 𝓝 a, ∀ n, R n z = Y z (R n a) := by
  obtain ⟨r, hr, H⟩ := eventually_nhds_iff_ball.1 (h.deriv_inv.and hR)
  filter_upwards [ball_mem_nhds a hr, h.inv] with z hz hi n
  have hd (x) (hx : x ∈ ball a r) : HasDerivAt (fun x => G x (R n x)) 0 x := by simpa using (H x hx).1.clm_apply ((H x hx).2 n)
  simpa [hi, h.one] using congrArg (Y z) (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
    (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (fun x hx => (hd x hx).deriv) hz (mem_ball_self hr))

def Near (N : ι → ℕ) (L : ι → ℝ) (Δ : ι → ℂ[X]) (a : ℂ) (P R : ι → ℂ → V) : Prop :=
  ∀ᶠ x in around ι a, Small N L fun n => P n (x n) - (Δ n).eval (x n) • R n (x n)

structure Nearly (N : ι → ℕ) (L : ι → ℝ) (B : ℂ → V →L[ℂ] V) (Δ : ι → ℂ[X]) (P : ι → ℂ → V) (a : ℂ) : Prop where
  thick : Thick N Δ
  moderate : ∀ᶠ x in around ι a, Small N 0 fun n => (Δ n).eval (x n)
  ordinary : AnalyticAt ℂ B a
  holo : ∀ n, Differentiable ℂ (P n)
  small : ∀ᶠ x in around ι a, Small N L fun n =>
    (Δ n).eval (x n) • (deriv (P n) (x n) - B (x n) (P n (x n))) - (derivative (Δ n)).eval (x n) • P n (x n)

theorem Nearly.exists_near (h : Nearly N L B Δ P a) : ∃ R, Solves B a R ∧ Near N L Δ a P R := by
  obtain ⟨Y, G, hY⟩ := exists_frame h.ordinary
  obtain ⟨c, hc⟩ := h.thick.exists_ratio (L := L) (Z := fun n z => G z (P n z))
    (hY.deriv_inv.mono fun z hz n => hz.differentiableAt.clm_apply (h.holo n z)) h.moderate (by
      filter_upwards [h.small, around_forall hY.deriv_inv, around_moderate N hY.deriv_inv.self_of_nhds.continuousAt] with x hx hd hG
      exact (hG.apply hx).congr fun n => by simp [((hd n).clm_apply (h.holo n _).hasDerivAt).deriv, neg_add_eq_sub])
  refine ⟨_, hY.solves c, ?_⟩
  filter_upwards [hc, around_forall hY.inv, around_moderate N hY.deriv.self_of_nhds.continuousAt] with x hx hi hm
  exact (hm.apply hx).congr fun n => by simp [hi]

theorem Nearly.near_iff (h : Nearly N L B Δ P a) (hR : Solves B a R) (hS : Solves B a S) (hn : Near N L Δ a P R) :
    Near N L Δ a P S ↔ Small N L fun n => R n a - S n a := by
  obtain ⟨Y, G, hY⟩ := exists_frame h.ordinary
  have e := around_forall (ι := ι) ((hY.eq hR).and ((hY.eq hS).and hY.inv))
  refine ⟨fun H => ?_, fun H => ?_⟩
  · obtain ⟨x, ⟨h0, hi⟩, hn, H, e, hG⟩ := ((h.thick.frequently a).and_eventually
      (Eventually.and hn (Eventually.and H (e.and (around_moderate N hY.deriv_inv.self_of_nhds.continuousAt))))).exists
    exact (hG.apply (hi.smul (H.sub hn))).congr fun n => by simp [(e n).1 n, (e n).2.1 n, (e n).2.2, smul_sub, h0]
  · filter_upwards [hn, e, h.moderate, around_moderate N hY.deriv.self_of_nhds.continuousAt] with x hx e hΔ hm
    exact (hx.add (hΔ.smul (hm.apply H))).congr fun n => by simp [(e n).1 n, (e n).2.1 n, smul_sub]

theorem exists_global {Ω : Set ℂ} (hΩ : IsOpen Ω) (h : ∀ a ∈ Ω, Nearly N L B Δ P a) (ha : a ∈ Ω) :
    ∃ S : ι → ℂ → V, (∀ n, ∀ z ∈ Ω, HasDerivAt (S n) (B z (S n z)) z) ∧ Near N L Δ a P S := by
  choose! R hR hn using fun a ha => (h a ha).exists_near
  let I : Submodule ℂ (ℂ → V) := {
    carrier := {f | ∀ z ∈ Ω, HasDerivAt f (B z (f z)) z}
    zero_mem' := fun z _ => (hasDerivAt_const z (0 : V)).congr_deriv (by simp)
    add_mem' := fun hf hg z hz => ((hf z hz).add (hg z hz)).congr_deriv (by simp)
    smul_mem' := fun c f hf z hz => ((hf z hz).const_smul c).congr_deriv (by simp) }
  obtain ⟨c, hc, hs⟩ := Small.exists_mem (N := N) (L := L) (f := (R a · a)) (I.map (LinearMap.proj a)) fun Φ h₁ h₂ => by
    refine ⟨fun z => Φ (R z · z), fun b hb => ?_, rfl⟩
    obtain ⟨Y, G, hY⟩ := exists_frame (h b hb).ordinary
    refine ((Eventually.self_of_nhds (hY.solves id) (Φ (R b · b))).congr_deriv (by simp [hY.one])).congr_of_eventuallyEq ?_
    filter_upwards [hΩ.mem_nhds hb, around_open (hn b hb), Eventually.eventually_nhds (hR b hb), hY.eq (hR b hb)] with z hz hn' hR' e
    rw [h₁ _ _ (((h z hz).near_iff (hR z hz) hR' (hn z hz)).1 hn'), funext e]
    exact h₂ (Y z) _
  choose S hS e using hc
  exact ⟨S, hS, ((h a ha).near_iff (hR a ha) ((hΩ.eventually_mem ha).mono fun z hz n => hS n z hz) (hn a ha)).2
    (hs.congr fun n => by rw [← e n]; rfl)⟩

end PCurvatureTheory.Conjugate.Horizontal
