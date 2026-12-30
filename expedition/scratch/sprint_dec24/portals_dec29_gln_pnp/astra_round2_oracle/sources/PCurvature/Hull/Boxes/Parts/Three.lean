import PCurvature.Hull.Boxes.Parts.Two

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter Topology NumberField Module Real
open Fintype (card)

variable {F : Type} [Field F] {m σ : Type} [Fintype σ] [DecidableEq σ] {W W' M p : ℕ} {ι : F →+* ℂ}

def spread (i : σ → Fin p) (z : Jet m σ W F) (W' : ℕ) : Jet m σ W' F := fun k => ∑ l with ∀ s, (k.2 s : ℕ) = i s + p * l s, z (k.1, l)

theorem spread_apply (i : σ → Fin p) (z : Jet m σ W F) (k) (l : σ → Fin W) (h : ∀ s, ((k : m × (σ → Fin W')).2 s : ℕ) = i s + p * l s) :
    spread i z W' k = z (k.1, l) := by
  refine Finset.sum_eq_single_of_mem l (by simpa using h) fun l' hl ne => (ne (funext fun s => Fin.ext ?_)).elim
  exact Nat.eq_of_mul_eq_mul_left (i s).pos (add_left_cancel (((Finset.mem_filter.1 hl).2 s).symm.trans (h s)))

theorem resize_spread (hW : W ≤ M) (e : W' = p * W) (i : σ → Fin p) (z : Jet m σ W F) :
    resize (p * M) (spread i z W') = spread i (resize M z) (p * M) := by
  ext k
  by_cases h : ∃ l : σ → Fin W, ∀ s, (k.2 s : ℕ) = i s + p * l s
  · obtain ⟨l, h⟩ := h
    have hk (s) : (k.2 s : ℕ) < W' := by nlinarith [h s, (i s).2, (l s).2]
    rw [spread_apply i _ k (fun s => (l s).castLE hW) h, resize_apply, dite_eq_left hk]
    exact (spread_apply i z (k.1, fun s => ⟨_, hk s⟩) l h).trans (by simp [resize_apply])
  · trans 0
    · exact dite_eq_right_iff.2 fun _ => Finset.sum_eq_zero fun l hl => (h ⟨l, (Finset.mem_filter.1 hl).2⟩).elim
    · exact (Finset.sum_eq_zero fun l hl => dite_eq_right fun hk => h ⟨fun s => ⟨_, hk s⟩, (Finset.mem_filter.1 hl).2⟩).symm

theorem congruent_of_pad [Fintype m] {𝔞 𝔟 : Ideal (𝓞 F)} {d d' : ℝ} {Y Y'} {Z Z' : Submodule F (Jet m σ W F)} (h : Congruent 𝔞 d Y Y') (hW : W ≤ M)
    (h𝔞 : 𝔞 ≤ 𝔟) (hd : d ≤ d') (hZ : Z.map (resize M) ≤ Y) (hZ' : Y' ≤ Z'.map (resize M)) : Congruent 𝔟 d' Z Z' := by
  obtain ⟨X, hX, hr, h⟩ := h
  refine ⟨Z ⊓ X.comap (resize M), inf_le_left, ?_, fun v hv => ?_⟩
  · have := (Submodule.finrank_sup_add_finrank_inf_eq (Z.map (resize M)) X).ge
    grw [Submodule.finrank_mono (sup_le hZ hX)] at this
    rw [Submodule.map_inf_eq_map_inf_comap, finrank_pad hW, finrank_pad hW] at this
    rify at this
    linarith
  · obtain ⟨u, hu, h⟩ := h _ (resize_mem_lattice (Submodule.map_le_iff_le_comap.2 inf_le_right) v hv)
    refine ⟨_, resize_mem_lattice (map_resize_le hW hZ') u hu, fun k => h𝔞 ?_⟩
    simpa [resize_resize hW] using forall_resize (P := (· ∈ 𝔞)) (x := resize M v - u) (zero_mem _) h k

variable [NumberField F] {φ : F ≃ₐ[ℚ] F} {Z : Submodule F (Jet m σ W F)} {Y : Submodule F (Jet m σ M F)}

theorem pad_lucas_le (hW : W ≤ M) (e : W' = p * W) (h : ∀ z ∈ Z.map (resize M), φ ∘ z ∈ Y) :
    (lucas p φ Z W').map (resize (p * M)) ≤ lucas p 1 Y (p * M) := by
  refine (Submodule.map_span_le _ _ _).2 fun v ⟨i, z, hz, hv⟩ => Submodule.subset_span ⟨i, _, h _ ⟨z, hz, rfl⟩, fun μ k => ?_⟩
  obtain rfl : v = spread i ((φ : F →+* F) ∘ z) W' := funext fun k => hv k.1 k.2
  rw [resize_spread hW e, ← comp_resize]
  rfl

theorem lucas_le_pad (hW : W ≤ M) (e : W' = p * W) (h : ∀ y ∈ Y, ⇑φ⁻¹ ∘ y ∈ Z.map (resize M)) :
    lucas p 1 Y (p * M) ≤ (lucas p φ Z W').map (resize (p * M)) := by
  refine Submodule.span_le.2 fun v ⟨i, y, hy, hv⟩ => ?_
  obtain ⟨z, hz, h⟩ := h y hy
  refine ⟨spread i ((φ : F →+* F) ∘ z) W', Submodule.subset_span ⟨i, z, hz, fun _ _ => rfl⟩, ?_⟩
  rw [resize_spread hW e, ← comp_resize, h]
  ext ⟨μ, k⟩
  simp [hv, spread]

theorem partThree [Fintype m] [Nonempty σ] (hι : ¬ComplexEmbedding.IsReal ι)
    (H : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → WordsThree F m σ 𝒰) : PartThree m σ ι := by
  intro 𝒰 hU B A w L a a' ha ε hε
  obtain ⟨num, den, hA⟩ := exists_names A
  obtain ⟨b, h1, hw, R, c, c', hc, hR⟩ :=
    ((eventually_gt_atTop 1).and ((eventually_gt_atTop (w : ℝ)).and (exists_between hι B num den w L ha))).exists
  have hb := one_pos.trans h1
  choose h hh H using fun φ : F ≃ₐ[ℚ] F => H 𝒰 hU Cut (𝓞 F) (Cut.limit b) (φ • ·) R c c' hc (ε / (2 * b) ^ card σ) (by positivity)
  obtain ⟨ψ, hψ⟩ := Finite.exists_min h
  refine ⟨h ψ, hh ψ, (eventually_all.2 H).mono fun p H hp 𝔭 h𝔭 hp𝔭 φ hφ t ht => ?_⟩
  obtain ⟨M, hM⟩ := exists_runs hU hb ht
  have hM' := hM.mul hp.pos
  filter_upwards [H φ hp 𝔭 h𝔭 hp𝔭 φ hφ M _ _ hM.fits hM'.fits, (hM.late (slight_const hU id)).eventually hR,
    (hM'.late (slight_const hU (φ • ·))).eventually hR, hM.width hw, hM'.width hw, hM.width (w := 1) (by simpa),
    hM.ratio.eventually_le_const (lt_two_mul_self hb), hM.top.eventually_gt_atTop 0] with N H low up hW hW' hn h2 h0
  specialize low A (hA 1 _ _)
  specialize up _ (hA φ _ _)
  dsimp only [Stage.env] at H low up
  rw [one_mul] at hn
  rw [div_le_iff₀ (by positivity)] at h2
  have hI : 𝔭 ^ ⌊h φ * M N⌋₊ ≤ 𝔭 ^ ⌊h ψ * ⌊t * N⌋₊⌋₊ :=
    Ideal.pow_le_pow_right (Nat.floor_mono (mul_le_mul (hψ φ) (mod_cast hn) (by positivity) (hh φ).le))
  have hd : ε / (2 * b) ^ card σ * (p * M N) ^ card σ ≤ ε * (p * ⌊t * N⌋₊) ^ card σ := by
    grw [h2]
    rw [mul_left_comm, mul_pow (2 * b), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  have e := mul_left_comm w p ⌊t * N⌋₊
  refine ⟨congruent_of_pad H.1 hW' hI hd (pad_lucas_le hW e fun z hz => ?_) up.2,
    congruent_of_pad H.2 hW' hI hd up.1 (lucas_le_pad hW e fun y hy => ?_)⟩
  · exact conj_mem_hull φ (by simp [move]) (low.1 hz)
  · exact low.2 (conj_mem_hull φ⁻¹ (by simp [move, Function.id_def]) hy)

end PCurvatureTheory.Hull.Boxes
