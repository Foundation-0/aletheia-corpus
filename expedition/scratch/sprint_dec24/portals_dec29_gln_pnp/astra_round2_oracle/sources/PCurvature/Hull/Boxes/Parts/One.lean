import PCurvature.Hull.Boxes.Parts.Length
import PCurvature.Hull.Boxes.Parts.Runs
import PCurvature.Hull.Boxes.Between
import PCurvature.Hull.Use.Small

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Module Real
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] {m σ Λ : Type} {W M : ℕ} {ι : F →+* ℂ}

theorem exists_small_names {I J : Type} [Fintype I] [Fintype J] {l : Filter ℕ} {A : ℕ → I → J → F} (h : ∀ i j, Small l (A · i j)) :
    ∃ num, ∃ den : {k : ℕ → 𝓞 F // Small l fun N => (k N : F)}, ∀ N M, Stage.Names ⟨N, M, (·.1 N)⟩ num den (A N) := by
  obtain ⟨d, h0, hd, hi⟩ := Small.exists_denominator fun x : I × J => h x.1 x.2
  exact ⟨fun i j => ⟨fun N => ⟨_, hi (i, j) N⟩, hd.mul (h i j)⟩, ⟨fun N => d N, hd⟩, fun N M => ⟨Nat.cast_ne_zero.2 (h0 N), fun _ _ => rfl⟩⟩

def term (c : ℂ) (l : Λ) : Jet (Λ × m) σ W ℂ →ₗ[ℂ] Jet m σ W ℂ := c • LinearMap.funLeft ℂ ℂ fun k => ((l, k.1), k.2)

variable [Fintype σ]

theorem resize_term (c : ℂ) (l : Λ) (x : Jet (Λ × m) σ W ℂ) : resize M (term c l x) = term c l (resize M x) := (resize M).map_smul c _

variable [Fintype m] [DecidableEq σ]

theorem norm_term_le [Fintype Λ] (c : ℂ) (l : Λ) (x : Jet (Λ × m) σ W ℂ) : ‖term c l x‖ ≤ ‖c‖ * ‖x‖ := by
  rw [term, LinearMap.smul_apply, norm_smul]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm x _

omit [NumberField F] in
theorem near_resize {S S'} {Z : Submodule F (Jet m σ W F)} {Z'} {r r' d : ℝ} (h : Near ι S Z r d) (hZ : Z.map (resize M) ≤ Z') {t : ℝ} (ht : 0 ≤ t)
    (hS : ∀ y ∈ S', ∃ x ∈ S, ‖y - t • resize M x‖ + t * r ≤ r') : Near ι S' Z' r' d := by
  obtain ⟨E, hE, h⟩ := h
  refine ⟨E.map (resize M), le_trans (mod_cast E.finrank_map_le _) hE, fun y hy => ?_⟩
  obtain ⟨x, hx, hr⟩ := hS y hy
  obtain ⟨z, hz, h⟩ := h x hx
  refine ⟨t • resize M z, Submodule.smul_of_tower_mem _ t ?_, ?_⟩
  · have := Submodule.mem_map_of_mem (f := resize M) hz
    rw [Submodule.map_sup, Submodule.map_span] at this
    refine SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono ?_) (E.map (resize M))) this
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, hZ ⟨v, hv, rfl⟩, comp_resize ι v⟩
  · grw [norm_sub_le_norm_sub_add_norm_sub y (t • resize M x), ← smul_sub, ← map_sub, norm_smul_of_nonneg ht, norm_resize_le, h, hr]

theorem partOne [Nonempty σ] (hι : ¬ComplexEmbedding.IsReal ι) (H : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → WordsOne F m σ 𝒰 ι) :
    PartOne m σ ι := by
  intro 𝒰 hU Λ _ c hc ε hε
  obtain ⟨δ, hδ, H⟩ := H 𝒰 hU Λ c hc ε hε
  obtain ⟨C, hC⟩ := hc.moderate
  refine ⟨δ, hδ, fun B A hA B' A' hA' w L a a' r r' ha hr h => ?_⟩
  obtain ⟨η, hη, hr⟩ : ∃ η > 0, r' < r - 2 * η := ⟨(r - r') / 3, by linarith, by linarith⟩
  obtain ⟨num, den, hA⟩ := exists_small_names hA
  obtain ⟨num', den', hA'⟩ := exists_small_names hA'
  obtain ⟨b, hb, hw, ⟨R, s, s', hs, hR⟩, hR'⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (w : ℝ)).and
    ((exists_between hι B num den w L ha).and (exists_body hι B' num' den' w)))).exists
  obtain ⟨R', hR'⟩ := hR' η hη (C + r - η)
  obtain ⟨M, hM⟩ := exists_runs_one hU hb
  have hk : Slight 𝒰 fun N (k : {k : ℕ → 𝓞 F // Small 𝒰 fun N => (k N : F)}) => k.1 N := fun k _ => k.2.house_le hU
  have hR := ((hM.late hk).eventually hR).mono fun N h => h _ (hA _ _)
  have hR' := ((hM.late hk).eventually hR').mono fun N h => h _ (hA' _ _)
  refine (H Cut _ _ _ hk M _ hM.fits R R' s s' _ r' hs hr ?_).mp ?_
  · filter_upwards [h, hR, hR', hC, (hM.late hk).eventually (boxes_lemma9 (card Λ + 1) 0 hη)] with N h hR hR' hC hN
    refine near_resize h hR.1 (exp_pos (η * N)).le ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, h⟩ := hR'.2 y hy
    refine ⟨∑ l, term (c l N) l x, ⟨x, hx, rfl⟩, ?_⟩
    change ‖∑ l, term (c l N) l y - _‖ + _ ≤ _
    simp only [map_sum, resize_term, Finset.smul_sum, ← Finset.sum_sub_distrib, ← (term _ _).map_smul_of_tower, ← map_sub]
    grw [norm_sum_le_of_le _ fun l _ => (norm_term_le _ l _).trans (mul_le_mul (hC l).2 h (norm_nonneg _) (exp_pos _).le)]
    calc _ = (card Λ + 1) * (M N : ℝ) ^ 0 * exp ((η - r) * N) := by simp only [← exp_add, Finset.sum_const, Finset.card_univ]; ring_nf
      _ ≤ _ := by grw [hN, ← exp_add]; exact exp_le_exp.2 (by linarith)
  · filter_upwards [hR, hR', hM.width hw] with N hR hR' hW h
    refine near_resize h (map_resize_le hW hR.2) zero_le_one ?_
    rintro _ ⟨x, hx, l, rfl⟩
    refine ⟨term (c l N) l (resize (M N) x), ⟨_, hR'.1 x hx, l, rfl⟩, ?_⟩
    change ‖term (c l N) l x - _‖ + _ ≤ _
    simp [resize_term, resize_resize hW]

end PCurvatureTheory.Hull.Boxes
