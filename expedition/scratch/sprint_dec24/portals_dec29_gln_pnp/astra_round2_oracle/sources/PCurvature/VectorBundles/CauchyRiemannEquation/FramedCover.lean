import PCurvature.VectorBundles.CauchyTransform
import PCurvature.Cusps.Main

noncomputable section
namespace PCurvatureTheory.Solve
open Set Metric Filter Topology Cusp GaussianFoundations.Existence.Dbar
open scoped ContDiff

variable {P : Finset ℂ} {e : ℕ} {U U' : Set ℂ}

structure Local (P : Finset ℂ) (e : ℕ) where
  V : Type
  [group : NormedAddCommGroup V]
  [space : NormedSpace ℂ V]
  [complete : CompleteSpace V]
  M : Cochain P (V →L[ℂ] V)
  n : ℕ
  rep : IsRep e M
  norm_le (i j) : ‖M i j‖ ≤ 2 ^ n
  pos : 0 < n

attribute [instance] Local.group Local.space Local.complete

def Framed (P : Finset ℂ) (e : ℕ) (U : Set ℂ) : Prop := ∃ C : ℕ, ∀ B : Local P e, ∃ E F, Trivial B.M U E F ∧
  ∀ i, ∀ z ∈ U, z ∉ P → ‖E i z‖ ≤ 2 ^ (C * B.n) ∧ ‖F i z‖ ≤ 2 ^ (C * B.n) * pole P z

theorem Framed.mono (h : Framed P e U) (s : ∀ {z}, z ∈ U' → z ∉ P → z ∈ U) : Framed P e U' :=
  have t {i : Chart P} {z} (m : z ∈ U') (k : z ∈ i.set) := s m (Chart.notMem k)
  h.imp fun _ h B => (h B).imp fun _ h => h.imp fun _ ⟨T, b⟩ => ⟨⟨fun m k => T.left (t m k) k, fun m k => T.right (t m k) k,
    fun m k => T.mul_inv (t m k) k, fun m k => T.inv_mul (t m k) k, fun m k => T.glued (t m k) k⟩, fun i z m k => b i z (s m k) k⟩

theorem framed_chart (j : Chart P) : Framed P e j.set :=
  ⟨1, fun B => ⟨fun i _ => B.M i j, fun i _ => B.M j i, ⟨by simp, by simp, fun m k => B.rep.inv k m, fun m k => B.rep.inv m k,
    fun m k l => (B.rep.trans k l m).symm⟩, fun i z _ _ => by grw [one_mul, ← one_le_pole]; simp [B.norm_le]⟩⟩

theorem framed_disc (he : 0 < e) (c : Option P) : Framed P e (disc c (radius P)) :=
  (exists_trivial P he).imp fun _ h B => (h _ B.M B.n B.rep B.norm_le B.pos c).imp fun _ h => h.imp fun _ h => ⟨h.1, fun i z m _ => h.2 i z m⟩

structure Patch (P : Finset ℂ) (e : ℕ) where
  (U core : Set ℂ)
  χ : ℂ → ℂ
  r : ℝ
  isOpen : IsOpen U
  isClosed : IsClosed core
  pos : 0 < r
  framed : Framed P e U
  smooth : ContDiff ℝ ∞ χ
  le_one (z) : ‖χ z‖ ≤ 1
  zero : ∀ z ∉ U, ∀ᶠ t in 𝓝 z, χ t = 0
  one : ∀ t ∈ core, ∀ z ∈ ball t r, χ z = 1
  bump : Bump (↑P)ᶜ (dbar χ)

theorem patch_at (he : 0 < e) (x : ℂ) : ∃ p : Patch P e, p.core ∈ 𝓝 x := by
  obtain ⟨U, fr, hU⟩ : ∃ U, Framed P e U ∧ ∀ᶠ z in 𝓝 x, z ∉ P → z ∈ U := by
    by_cases m : x ∈ P
    · exact ⟨_, framed_disc he (some ⟨x, m⟩), (mem_nhdsWithin_iff_eventually.1 (disc_mem (some ⟨x, m⟩) (radius_pos P))).mono
        fun z h k => h fun e => k (e ▸ m)⟩
    · exact ⟨_, framed_chart _, mem_of_superset (Chart.mem_nhds (Chart.mem_at m)) fun _ h _ => h⟩
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.1 (hU.and ((P.erase x).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)))
  refine ⟨⟨ball x r, closedBall x (r / 4), cut x r, r / 4, isOpen_ball, isClosed_closedBall, by positivity, fr.mono fun m => (h _ m).1,
    (bump_cut x hr).1, by simp [cut, abs_of_nonneg model.nonneg, model.le_one], fun _ => (bump_cut x hr).zero, fun t m z k => cut_eq_one ?_,
    (bump_wirtinger_cutoff x hr).mono fun z m k => (h z m.1).2 (Finset.mem_erase.2 ⟨?_, k⟩)⟩, closedBall_mem_nhds _ (by positivity)⟩
  · rw [mem_ball] at k ⊢; linarith [mem_closedBall.1 m, dist_triangle z t x]
  · rintro rfl; exact m.2 (mem_ball_self (half_pos hr))

theorem patch_far (P : Finset ℂ) (he : 0 < e) : ∃ (p : Patch P e) (R : ℝ), p.core = (ball 0 R)ᶜ := by
  set R := (radius P)⁻¹
  have hR : 0 < R := inv_pos.2 (radius_pos P)
  have h4 : 0 < 4 * R := by positivity
  have B := bump_cut 0 h4
  have mem {z} : z ∈ disc (none : Option P) (radius P) ↔ R < ‖z‖ := mem_disc_none (radius_pos P)
  refine ⟨⟨_, (ball 0 (5 * R))ᶜ, fun z => 1 - cut 0 (4 * R) z, R, isOpen_disc none _, isOpen_ball.isClosed_compl, hR, framed_disc he none,
    contDiff_const.sub B.1, fun z => ?_, fun z m => ?_, fun t m z k => ?_, ?_⟩, _, rfl⟩
  · rw [cut]; norm_cast; rw [Real.norm_of_nonneg (sub_nonneg.2 model.le_one)]; exact sub_le_self _ model.nonneg
  · exact (isOpen_ball.eventually_mem (show z ∈ ball 0 (4 * R / 2) by rw [mem_ball_zero_iff]; linarith [not_lt.1 (mem.not.1 m)])).mono
      fun t k => by simp [cut_eq_one k]
  · rw [B.eq_zero, sub_zero]; simp only [mem_compl_iff, mem_ball, not_lt] at m k ⊢; linarith [dist_triangle_left t 0 z]
  · rw [show dbar (fun z => 1 - cut 0 (4 * R) z) = fun z => -1 * dbar (cut 0 (4 * R)) z by ext; simp [dbar_sub (differentiableAt_const _) B.diff]]
    exact ((bump_wirtinger_cutoff 0 h4).mul fun _ _ => contDiffAt_const).mono fun z m =>
      notMem_of_disc (mem.2 (by linarith [not_lt.1 (mem_ball_zero_iff.not.1 m.2)]))

theorem exists_patches (P : Finset ℂ) (he : 0 < e) : ∃ (s : Finset (Patch P e)) (ψ : Patch P e → ℂ → ℝ), (∀ z, ∑ p ∈ s, ψ p z = 1) ∧
    ∀ p ∈ s, ContDiff ℝ ∞ (ψ p) ∧ (∀ z, ‖ψ p z‖ ≤ 1) ∧ ∀ z ∉ p.core, ψ p z = 0 := by
  classical
  obtain ⟨q, R, hq⟩ := patch_far P he
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : ℂ) R).elim_finite_subcover (fun p : Patch P e => interior p.core) (fun _ => isOpen_interior)
    fun x _ => mem_iUnion.2 ((patch_at he x).imp fun _ => mem_interior_iff_mem_nhds.2)
  choose f sup sm ra using fun p : Patch P e => (isOpen_interior (s := p.core)).exists_contDiff_support_eq (n := ⊤)
  have nn p z : 0 ≤ f p z := (ra p (mem_range_self z)).1
  have pos z : 0 < ∑ p ∈ insert q s, f p z := by
    obtain ⟨p, m, k⟩ : ∃ p ∈ insert q s, z ∈ interior p.core := by
      by_cases m : z ∈ closedBall 0 R
      · obtain ⟨p, m, k⟩ := mem_iUnion₂.1 (hs m); exact ⟨p, by simp [m], k⟩
      · exact ⟨q, by simp, by rw [hq, interior_compl]; exact fun k => m (closure_ball_subset_closedBall k)⟩
    exact Finset.sum_pos' (fun p _ => nn p z) ⟨p, m, (nn p z).lt_of_ne' ((sup p).ge k)⟩
  refine ⟨insert q s, fun p z => f p z / ∑ p ∈ insert q s, f p z, fun z => by rw [← Finset.sum_div, div_self (pos z).ne'], fun p m =>
    ⟨(sm p).div (.sum fun p _ => sm p) fun z => (pos z).ne', fun z => ?_, fun z k => ?_⟩⟩
  · rw [Real.norm_of_nonneg (div_nonneg (nn p z) (pos z).le), div_le_one (pos z)]; exact Finset.single_le_sum (fun p _ => nn p z) m
  · exact div_eq_zero_iff.2 (.inl (not_not.1 fun n => k (interior_subset ((sup p).le n))))

end PCurvatureTheory.Solve
