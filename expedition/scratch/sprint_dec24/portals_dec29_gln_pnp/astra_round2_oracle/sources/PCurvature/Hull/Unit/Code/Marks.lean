import PCurvature.Hull.Unit.Code.Value
import GaussianModel.Foundations.Theta.Marks.Main

noncomputable section
namespace PCurvatureTheory.Hull.Thin
open GaussianFoundations GaussianFoundations.Theta GaussianFoundations.Theta.Marks
open Ideles hiding Class
open Finset Filter Module
open ZMod (toAddCircle)
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {C C' : ℝ}

theorem marksSeparate (𝓜 : Responses K L) [Lines 𝓜] [PrimeFacts K] (bub : Bubbles 𝓜 C) (H : HasCharges L C') : MarksSeparate 𝓜 := by
  obtain ⟨c, pc, ε, pε, B, pB, H⟩ := exists_marks K H 𝓜.site
  obtain ⟨γ, pγ, m₀, short⟩ := exists_short bub pc
  obtain ⟨μ, pμ, share⟩ := exists_part 𝓜
  obtain ⟨δ, pδ, gain⟩ : ∃ δ > 0, 9 * δ = ε * γ * (μ / 2) := ⟨ε * γ * μ / 18, by positivity, by ring⟩
  obtain ⟨b, pb, fine⟩ := eventually_fine.1 (short.and ((share _ (half_pos pδ)).and (share _ (half_pos pμ))))
  refine ⟨fun u one n => ⟨δ / (B / δ), by positivity, b, pb, fun a pa => ?_⟩⟩
  obtain ⟨W, F, cW, rep, diff⟩ := exists_moderate u pa b
  obtain ⟨N, y, test, s, lt, hy, H⟩ := H δ pδ u n W F cW
  obtain ⟨T, hT⟩ : ∃ T : Test 𝓜, ∀ z, ‖arch z‖ ≤ 2⁻¹ → T.y z = y z :=
    ⟨{ N, y z := if ‖arch z‖ ≤ 2⁻¹ then y z else ⊤
       isTest := ((IsTest.ball test.ne_zero 0 (ρ := 2⁻¹) (by simp)).prod test).of_dependsOn test.ne_zero dvd_rfl (by simp +contextual)
       off z := by split; exacts [(hy z).1, Class.top _]
       neutral z := by split; exacts [(hy z).2.1, Class.top _]
       eq_top z := by simp [show y z ≠ ⊤ from fun e => lt.ne' (by simpa [e] using (hy z).2.2)] }, by simp +contextual⟩
  have mark {x z t} (h : (T.line x z).mark t ≠ ⊤) : (T.line x z).mark t = y (site x z t) := by simp [mark_ne_top.1 h, hT]
  refine ⟨T, ?_⟩
  filter_upwards [eventually_ge_atTop m₀, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat (B / δ)).eventually_le_const pδ]
    with m l pm big x hx z hz out
  obtain ⟨short, near, half⟩ := fine (u * x) (by simpa [one] using hx.2)
  have near' := (fine x hx.2).2.1 T z
  have read x : 0 ∈ (T.line x z).readers := by simpa [hz, T.eq_top]
  obtain ⟨x', i, k, e⟩ := rep x hx
  have e' : u * x' * diag k = u * x := by rw [mul_assoc, e]
  have mem {x' x a b} (e : x' * diag k = x) (i : a ∈ Ideles.box x z) (j : b ∈ Ideles.box x z) : x'.1 * algebraMap K _ (k * a - k * b) ∈ cube K 2 :=
    sub_mem_of_box (mem_box_diag.1 (e ▸ i)) (mem_box_diag.1 (e ▸ j))
  obtain ⟨V, hV⟩ := (H x' i z).2
  rw [div_le_iff₀' (by positivity)]
  refine separate V pε pδ pm big (read x) (read _) (fun t h => ?_) (fun t h => ?_) (fun t h => by rw [mark h, (hy _).2.2])
    (short T z _ (fun a b p q n => ?_) m l) ?_ (by rw [gain]; gcongr; linarith [(abs_lt.1 (half T z)).1])
  · rw [mark h, ← e, site_mul_diag]; simpa using (hV _ (diff x' i _ (.inl (mem e (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).1
  · rw [mark h, ← e', site_mul_diag]; simpa using (hV _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 h).1 (zero_mem_box.2 hz))))).2
  · have := (H x' i (site (u * x') z (k * b))).1 _ (diff x' i _ (.inr (mem e' (mark_ne_top.1 p).1 (mark_ne_top.1 q).1))) (by simpa [sub_eq_zero])
    rw [site_site, add_sub_cancel, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, (hy _).2.2, (hy _).2.2] at this
    rw [mark p, mark q, ← e', site_mul_diag, site_mul_diag]; linarith
  · linarith [abs_sub_le (part (T.line x z)) μ (part (T.line (u * x) z)), abs_sub_comm μ (part (T.line (u * x) z)), near T z]

end PCurvatureTheory.Hull.Thin
