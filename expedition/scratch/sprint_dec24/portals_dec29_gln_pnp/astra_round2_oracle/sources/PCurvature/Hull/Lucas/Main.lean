import PCurvature.Hull.Lucas.Covariant
import PCurvature.Hull.Lucas.Digits
import PCurvature.Hull.Lucas.Frobenius
import PCurvature.Hull.Lengths.Dictionary
import PCurvature.Hull.Steps.Main

noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground Lucas
open GaussianFoundations.Motives (GalQ)

variable [Ground] {F : Type} [Field F] [NumberField F] {m σ γ α : Type} [Fintype m] [Fintype σ] [DecidableEq σ]

theorem Lucas.exists_spans [Algebra F Qbar] (P : Params F γ α) (R : Recipe F m σ γ α) (B : Board σ) {φ : F ≃ₐ[ℚ] F} {g : GalQ}
    (h : ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar (φ x)) {cut : τ → γ → ℕ} (r : ∀ c, B.M.Ratio (cut · c) (P.share c)) (a : ℝ) :
    ∃ X, Steps.Spans B.frame (algebraMap F Qbar) (B.space m) (fun i => R.hull ⟨φ, cut i, P.const i⟩ (B.M i) a) X ∧
      (∀ b < a, P.hull R b B g ≤ X) ∧ X ≤ P.hull R a B g := by
  obtain ⟨X, s, lo, hi⟩ := Steps.exists_spans B.frame (B.space _) (B.space _) (B.space m) (P.adm_mat B φ r R.test) (P.adm_mat B φ r R.out)
    (s := fun i => a * B.M i) ((Tendsto.mul_const a B.M.ratio_scale).congr fun i => by simp only [Width.N_val]; ring)
  simp only [Params.hull, ← P.op_mat B h r]
  exact ⟨X, s, fun b l => lo _ (mul_lt_mul_of_pos_left l B.pos), hi⟩

theorem Lucas.eventually_congruent [Algebra F Qbar] [Nonempty σ] (P : Params F γ α) (R : Recipe F m σ γ α) {φ : F ≃ₐ[ℚ] F} {g : GalQ}
    (lift : ∀ x, g (algebraMap F Qbar x) = algebraMap F Qbar (φ x)) {Q : Width τ} [Q.Linear] (q : 0 < Q.scale) (p : ℕ+) {cut cut' : τ → γ → ℕ}
    (r : ∀ c, Q.Ratio (cut · c) (P.share c)) (r' : ∀ c, (Q.times p).Ratio (cut' · c) (P.share c)) {𝔭 V} {a a' ε h s : ℝ} (lt : a < a') (pos : 0 ≤ h)
    (depth : Lengths.Depth matrices (algebraMap F Qbar) 𝔭 s V) (half : 2 * (h * Q.scale) ≤ s) {S : Set Site} (c : S.Countable)
    (near : ∀ B B' : Board σ, B.M = Q → Avoid S B.leg → Avoid S B'.leg → B'.M.scale = p * B.M.scale → (∀ s, (B.leg s).Coarser (B'.leg s).toActs p) →
      distAt V (P.hull R a B g) (P.hull R a B' 1) < ε) : ∀ᶠ i in τ.𝒰,
    let lower a := lucas p 1 (R.hull ⟨φ, cut i, P.const i⟩ (Q i) a) (p * Q i)
    let upper a := R.hull ⟨1, cut' i, P.const i⟩ (p * Q i) a
    let C := Congruent (𝔭.asIdeal ^ ⌊h * Q i⌋₊) (2 * ε * (p * Q i) ^ Fintype.card σ)
    C (lower a) (upper a') ∧ C (upper a) (lower a') := by
  have q' : 0 < (Q.times p).scale := by simpa
  obtain ⟨G, d, off⟩ := Board.exists_legs σ (Q.times p) c
  obtain ⟨H, d', width, frame, equiv, act, coarse, spread⟩ := exists_coarser (F := F) (m := m) q p q' G d
  specialize near ⟨Q, q, H, d', width, frame, equiv, act⟩ (.ofLegs q' G d) rfl ⟨d', fun s => (coarse s).1 ▸ off s⟩ ⟨d, off⟩ (Q.scale_times p) fun s => (coarse s).2
  rw [distAt_eq depth.1] at near
  choose X x lo hi using Lucas.exists_spans P R ⟨Q, q, H, d', width, frame, equiv, act⟩ lift r
  choose Y y lo' hi' using Lucas.exists_spans P R (.ofLegs q' G d) (φ := 1) (g := 1) (fun _ => rfl) r'
  filter_upwards [depth.congruent (spread _ _ _ (x a)) (y a')
      ((excess_mono₃ ((red V).mono (hi a)) ((red V).mono (lo' a' a lt))).trans_lt ((excess_le_dist₂ ..).trans_lt near)) (Q.ratio_N (Q.ratio_len pos)) half,
    depth.congruent (y a) (spread _ _ _ (x a'))
      ((excess_mono₃ ((red V).mono (hi' a)) ((red V).mono (lo a' a lt))).trans_lt ((excess_le_dist₂ ..).trans_lt ((dist_comm ..).trans_lt near)))
      (Q.ratio_N (Q.ratio_len pos)) half] with i up down
  rw [← Nat.cast_mul, ← Nat.cast_pow, ← show _ = (p * Q i) ^ Fintype.card σ from (Board.ofLegs q' G d).width_eq i]; exact ⟨up, down⟩

variable (F m σ) in
theorem wordsThree [Nonempty σ] {𝒰 : Ultrafilter ℕ} {n : τ → ℕ} (lim : Tendsto n τ.𝒰 𝒰) (r : (Width.N τ).Ratio n 1) : WordsThree F m σ 𝒰 := by
  intro γ α share k R a a' lt ε pos
  let : Algebra F Qbar := (IsAlgClosed.lift (R := ℚ)).toAlgebra
  let P : Params F γ α := ⟨share, fun _ => k, fun _ => .const _⟩
  obtain ⟨S, c, near⟩ := thick_descends (Descends.hull P R a) (div_pos pos three_pos)
  obtain ⟨θ, near, (θ0 : 0 < θ)⟩ := (((Pascal.eventually_thick _).1 near).and self_mem_nhdsWithin).exists
  obtain ⟨l, near, j, comp, frob⟩ := (near.and (eventually_frob (algebraMap F Qbar))).exists
  refine ⟨θ / 2, half_pos θ0, ?_⟩
  filter_upwards [frob, Nat.cofinite_eq_atTop ▸ ((eventually_cofinite.1 near).image Subtype.val).eventually_cofinite_notMem]
    with p frob near prime 𝔭 isPrime mem φ fermat M cut cut' fits fits'
  obtain ⟨𝔭, rfl⟩ : ∃ v : Ideles.Place F, v.asIdeal = 𝔭 := ⟨⟨𝔭, isPrime, fun e => prime.ne_zero (by simpa [e] using mem)⟩, rfl⟩
  obtain ⟨𝔓, g, under, frob, lift⟩ := frob prime 𝔭 φ ⟨mem, fermat⟩
  obtain ⟨B, eq, ratio⟩ := fits.exists_board σ lim r
  replace near := of_not_not (fun h => near ⟨⟨p, prime⟩, h, rfl⟩) 𝔓 g frob
  obtain ⟨s, deep, depth⟩ := Lengths.Depth.part (W := matrices) (algebraMap _ Qbar) j under prime mem (mul_pos θ0 B.pos)
  rw [comp] at depth
  obtain ⟨p, rfl⟩ : ∃ q : ℕ+, q = p := ⟨⟨p, prime.pos⟩, rfl⟩
  refine Ultrafilter.frequently_iff_eventually.1 (lim.frequently (Eventually.frequently ?_))
  filter_upwards [eq, Lucas.eventually_congruent (ε := ε / 2) (cut' := (cut' <| n ·)) P R lift B.pos p ratio
    (fun c => ((fits'.share c).comp lim).congr' (eq.mono fun i e => by simp [e])) lt (half_pos θ0).le depth (by linarith) c fun A A' e d d' s c => by
      have := near A A' d d' s c
      rw [Pascal.depth, Real.exp_log A.pos, e] at this
      exact this.trans_lt (by linarith)] with i eq h
  rw [mul_div_cancel₀ _ two_ne_zero] at h
  rw [← eq]; exact h

end PCurvatureTheory.Hull
