import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.TraceProjector
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice
import ZilberPink.Siegel.WeaklySpecial.SliceChart
import ZilberPink.Siegel.WeaklySpecial.DomainsThroughPoint
import ZilberPink.Siegel.WeaklySpecial.SpecialDomains
import ZilberPink.Siegel.WeaklySpecial.CMDensity.TraceForm
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

private lemma eq_zero_of_mul_nonpos_of_tendsto {G : ℝ → ℝ} {L : ℝ}
    (hG : Filter.Tendsto G (nhds 0) (nhds L)) (h : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0) : L = 0 := by
  by_contra hL
  rcases lt_or_gt_of_ne hL with hL | hL
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), G ε < 0 := hG.eventually (gt_mem_nhds hL)
    obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos_of_neg_of_neg hε3 hε2
    linarith
  · have h1 : ∀ᶠ ε in nhds (0 : ℝ), 0 < G ε := hG.eventually (lt_mem_nhds hL)
    obtain ⟨ε, ⟨hε1, hε2⟩, hε3⟩ :=
      ((h.and h1).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        |>.exists
    have : 0 < ε * G ε := mul_pos hε3 hε2
    linarith

private lemma sliceRealPart_ofReal_smul {g : ℕ} (τ₀ s : Pt g) (ε : ℝ) :
    sliceRealPart τ₀ ((ε : ℂ) • s) = ε • sliceRealPart τ₀ s := by
  ext i j
  simp [sliceRealPart, xi, Matrix.mul_smul, Matrix.smul_mul]
  ring

private lemma trace_mul_eq_zero_of_localMin {g : ℕ} (𝔥 : Lie g) (τ₁ : Pt g) (t : Mat g ℚ)
    (hN : Nor 𝔥 τ₁)
    (hmin : ∀ᶠ τ in nhdsWithin τ₁ (ws 𝔥 τ₁), -(toR t * cx τ₁).trace ≤ -(toR t * cx τ).trace) :
    ∀ Y ∈ rs 𝔥, Y ∈ anti τ₁ → IsSymplecticLie Y → (toR t * cx τ₁ * Y).trace = 0 := by
  intro Y hYr hYa hYsp
  have hs₁ : τ₁ ∈ siegel g := hN.1
  have h6 := L6_holds g τ₁ hs₁
  have h7 := L7_holds g τ₁ hs₁
  have h8 := L8_holds g 𝔥 τ₁ hN
  have hcx : ContinuousOn (cx (g := g)) (siegel g) := (L1_holds g).2.2.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y hYa hYsp
  have hslice : s ∈ slice 𝔥 τ₁ := ((h7.2.2.2 𝔥 hN).1 s).2 ⟨hsym, hsY ▸ hYr⟩
  obtain ⟨O, hO, hdisc⟩ := h6.2.2.2.2.1
  have hco₀ : co τ₁ τ₁ = 0 := h6.2.2.1
  have h0disc : (0 : Pt g) ∈ disc τ₁ := by
    have := (h6.1 τ₁ hs₁).1
    rwa [hco₀] at this
  have hunco₀ : siegelChartInverse τ₁ 0 = τ₁ := by
    have := (h6.1 τ₁ hs₁).2
    rwa [hco₀] at this
  set p : ℝ → Pt g := fun ε => (ε : ℂ) • s with hp
  have hpc : Continuous p := Complex.continuous_ofReal.smul continuous_const
  have hp0 : p 0 = 0 := by simp [hp]
  have hpdisc : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ disc τ₁ := by
    have hO0 : (0 : Pt g) ∈ O := by
      rw [hdisc] at h0disc
      exact h0disc.1
    have hev : ∀ᶠ ε in nhds (0 : ℝ), p ε ∈ O :=
      hpc.continuousAt.preimage_mem_nhds (by rw [hp0]; exact hO.mem_nhds hO0)
    filter_upwards [hev] with ε hε
    rw [hdisc]
    exact ⟨hε, hsym.smul _⟩
  have hpt : Filter.Tendsto p (nhds 0) (nhdsWithin 0 (disc τ₁)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa [hp0] using hpc.tendsto 0, hpdisc⟩
  have hγ : Filter.Tendsto (fun ε => siegelChartInverse τ₁ (p ε)) (nhds 0) (nhds τ₁) := by
    have := ((h6.2.2.2.2.2.2 0 h0disc).tendsto).comp hpt
    rwa [hunco₀] at this
  have hγws : ∀ᶠ ε in nhds (0 : ℝ), siegelChartInverse τ₁ (p ε) ∈ ws 𝔥 τ₁ := by
    filter_upwards [hpdisc] with ε hε
    have hsg := (h6.2.1 _ hε).1
    refine (h8 _ hsg).2 ?_
    rw [(h6.2.1 _ hε).2.1]
    exact Submodule.smul_mem _ _ hslice
  have hγsg : ∀ᶠ ε in nhds (0 : ℝ), siegelChartInverse τ₁ (p ε) ∈ siegel g := by
    filter_upwards [hpdisc] with ε hε
    exact (h6.2.1 _ hε).1
  have hev := (tendsto_nhdsWithin_iff.2 ⟨hγ, hγws⟩).eventually hmin
  have hJ : Filter.Tendsto (fun ε => cx (siegelChartInverse τ₁ (p ε))) (nhds 0) (nhds (cx τ₁)) :=
    ((hcx τ₁ hs₁).tendsto).comp (tendsto_nhdsWithin_iff.2 ⟨hγ, hγsg⟩)
  set G : ℝ → ℝ := fun ε => (toR t * (Y * cx τ₁ - cx (siegelChartInverse τ₁ (p ε)) * Y)).trace with hGdef
  have hGc : Continuous fun M : Mat g ℝ => (toR t * (Y * cx τ₁ - M * Y)).trace :=
    (continuous_const.matrix_mul (continuous_const.sub
      (continuous_id.matrix_mul continuous_const))).matrix_trace
  have hG : Filter.Tendsto G (nhds 0) (nhds ((toR t * (Y * cx τ₁ - cx τ₁ * Y)).trace)) :=
    (hGc.tendsto _).comp hJ
  have hkey : ∀ᶠ ε in nhds (0 : ℝ), ε * G ε ≤ 0 := by
    filter_upwards [hpdisc, hev] with ε hε hm
    have hc := (h7.2.2.1 _ hε).1
    rw [hp, sliceRealPart_ofReal_smul, hsY] at hc
    set Jε := cx (siegelChartInverse τ₁ ((ε : ℂ) • s)) with hJε
    have h' : Jε + ε • (Jε * Y) = cx τ₁ + ε • (Y * cx τ₁) := by
      simpa [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul] using hc
    have hk : toR t * Jε = toR t * cx τ₁ + ε • (toR t * (Y * cx τ₁ - Jε * Y)) := by
      have : Jε = cx τ₁ + ε • (Y * cx τ₁ - Jε * Y) := by
        rw [smul_sub, ← add_sub_assoc, ← h']
        abel
      conv_lhs => rw [this]
      rw [mul_add, Matrix.mul_smul]
    have htr : (toR t * Jε).trace = (toR t * cx τ₁).trace + ε * G ε := by
      rw [hk, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have hm' : -(toR t * cx τ₁).trace ≤ -(toR t * Jε).trace := hm
    linarith
  have hL := eq_zero_of_mul_nonpos_of_tendsto hG hkey
  have hanti : cx τ₁ * Y + Y * cx τ₁ = 0 := by
    simpa [anti] using hYa
  have hYJ : Y * cx τ₁ = -(cx τ₁ * Y) := eq_neg_of_add_eq_zero_right hanti
  rw [hYJ, ← neg_add', ← two_smul ℝ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc] at hL
  linarith

private lemma trace_eq_zero_of_anticommute {g : ℕ} {J M : Mat g ℝ} (hJ : J * J = -1)
    (hM : J * M = -(M * J)) : M.trace = 0 := by
  have h2 : M * J * J = -M := by rw [Matrix.mul_assoc, hJ, Matrix.mul_neg, Matrix.mul_one]
  have h3 : J * (M * J) = M := by rw [← Matrix.mul_assoc, hM, Matrix.neg_mul, h2, neg_neg]
  have := Matrix.trace_mul_comm (M * J) J
  rw [h2, h3, Matrix.trace_neg] at this
  linarith

private lemma isSymplecticLie_map_ratCast {g : ℕ} {A : Mat g ℚ} (h : IsSymplecticLie A) :
    IsSymplecticLie (A.map (Rat.cast : ℚ → ℝ)) := by
  have hJ : J (Fin g) ℝ = (J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply] <;>
      split_ifs <;> simp
  have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h
  simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply] at this
  unfold IsSymplecticLie
  rw [hJ, ← Matrix.transpose_map]
  exact this

private lemma isSymplecticLie_of_mem_realSpan_symplectic {g : ℕ} {𝔥 : Lie g} (h : InSymplecticLieAlgebra₂ 𝔥) {Y : Mat g ℝ}
    (hY : Y ∈ rs 𝔥) : IsSymplecticLie Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact isSymplecticLie_map_ratCast (h A hA)
  | zero => simp [IsSymplecticLie]
  | add x y _ _ hx hy =>
    unfold IsSymplecticLie at *
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold IsSymplecticLie at *
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private lemma bracket_mem_realSpan {g : ℕ} {𝔥 : Lie g} {τ : Pt g} (hN : Nor 𝔥 τ) {Y : Mat g ℝ}
    (hY : Y ∈ rs 𝔥) : cx τ * Y - Y * cx τ ∈ rs 𝔥 := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact hN.2.2 A hA
  | zero => simp
  | add x y _ _ hx hy =>
    convert add_mem hx hy using 1
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  | smul a x _ hx =>
    convert Submodule.smul_mem _ a hx using 1
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private lemma mem_anti_iff {g : ℕ} {τ : Pt g} {Y : Mat g ℝ} :
    Y ∈ anti τ ↔ cx τ * Y + Y * cx τ = 0 := by
  simp [anti, LinearMap.mem_ker]

private lemma commute_of_trace_eq_zero {g : ℕ} (𝔥 : Lie g) (τ₁ : Pt g) (t : Mat g ℚ)
    (hN : Nor 𝔥 τ₁) (ht : t ∈ 𝔥)
    (hc : ∀ Y ∈ rs 𝔥, Y ∈ anti τ₁ → IsSymplecticLie Y → (toR t * cx τ₁ * Y).trace = 0) :
    cx τ₁ * toR t = toR t * cx τ₁ := by
  have hJJ : cx τ₁ * cx τ₁ = -1 := ((L1_holds g).1 τ₁ hN.1).1
  have h1 : cx τ₁ * cx τ₁ + 1 = 0 := by rw [hJJ]; simp
  have h5 := L5_holds g 𝔥 τ₁ hN
  have hT : toR t ∈ rs 𝔥 := Submodule.subset_span ⟨t, ht, rfl⟩
  have hanti : ∀ Z, Z ∈ anti τ₁ ↔ cx τ₁ * Z + Z * cx τ₁ = 0 := fun Z => mem_anti_iff
  set J := cx τ₁ with hJdef
  set T := toR t with hTdef
  set P := T + J * T * J with hPdef
  set K := T - J * T * J with hKdef
  have hP : P ∈ rs 𝔥 := add_mem hT (h5.1 T hT)
  have hPJ : J * P = -(P * J) := by
    have e : J * P + P * J = (J * J + 1) * T * J + J * T * (J * J + 1) := by
      rw [hPdef]; noncomm_ring
    rw [h1] at e
    simp at e
    exact eq_neg_of_add_eq_zero_left e
  have hKJ : J * K - K * J = 0 := by
    have e : J * K - K * J = -((J * J + 1) * T * J) + J * T * (J * J + 1) := by
      rw [hKdef]; noncomm_ring
    rw [h1] at e
    simpa using e
  set Q := J * P - P * J with hQdef
  have hQ : Q ∈ rs 𝔥 := bracket_mem_realSpan hN hP
  have hQJ : J * Q + Q * J = 0 := by
    have e : J * Q + Q * J = (J * J + 1) * P - P * (J * J + 1) := by
      rw [hQdef]; noncomm_ring
    rw [h1] at e
    simpa using e
  have hQ0 : Q = 0 := by
    refine h5.2.1 Q hQ fun Z hZ => ?_
    set Zp := Z + J * Z * J with hZp
    set Zk := Z - J * Z * J with hZk
    have hZprs : Zp ∈ rs 𝔥 := add_mem hZ (h5.1 Z hZ)
    have hZpJ : J * Zp + Zp * J = 0 := by
      have e : J * Zp + Zp * J = (J * J + 1) * Z * J + J * Z * (J * J + 1) := by
        rw [hZp]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hZkJ : J * Zk - Zk * J = 0 := by
      have e : J * Zk - Zk * J = -((J * J + 1) * Z * J) + J * Z * (J * J + 1) := by
        rw [hZk]; noncomm_ring
      rw [h1] at e
      simpa using e
    have hc' := hc Zp hZprs ((hanti Zp).2 hZpJ) (isSymplecticLie_of_mem_realSpan_symplectic hN.2.1 hZprs)
    have hKtr : (K * J * Zp).trace = 0 := by
      refine trace_eq_zero_of_anticommute hJJ (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (K * J * Zp) + K * J * Zp * J = (J * K - K * J) * J * Zp + K * J * (J * Zp + Zp * J) := by
        noncomm_ring
      rw [e, hKJ, hZpJ]
      simp
    have hQk : (Q * Zk).trace = 0 := by
      refine trace_eq_zero_of_anticommute hJJ (eq_neg_of_add_eq_zero_left ?_)
      have e : J * (Q * Zk) + Q * Zk * J = (J * Q + Q * J) * Zk - Q * (J * Zk - Zk * J) := by
        noncomm_ring
      rw [e, hQJ, hZkJ]
      simp
    have hPtr : (P * J * Zp).trace = 0 := by
      have e : P * J * Zp = (2 : ℝ) • (T * J * Zp) - K * J * Zp := by
        rw [hPdef, hKdef]; rw [two_smul]; noncomm_ring
      rw [e, Matrix.trace_sub, Matrix.trace_smul, hc', hKtr]
      simp
    have hQp : (Q * Zp).trace = 0 := by
      have e : Q * Zp = -((2 : ℝ) • (P * J * Zp)) := by
        rw [hQdef, hPJ, two_smul]; noncomm_ring
      rw [e, Matrix.trace_neg, Matrix.trace_smul, hPtr]
      simp
    have e : (2 : ℝ) • (Q * Z) = Q * Zp + Q * Zk := by
      rw [hZp, hZk, two_smul]; noncomm_ring
    have := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_add, hQp, hQk] at this
    simpa using this
  have hP0 : P = 0 := by
    have hPJ' : J * P + P * J = 0 := by rw [hPJ]; abel
    have e : J * Q + (2 : ℝ) • P = (J * J + 1) * P + P * (J * J + 1) - (J * P + P * J) * J := by
      rw [hQdef, two_smul]; noncomm_ring
    rw [hQ0, h1, hPJ'] at e
    simp only [Matrix.mul_zero, zero_add, Matrix.zero_mul, add_zero, sub_zero] at e
    have e' : (2 : ℝ) • P = 0 := by simpa using e
    exact (smul_eq_zero.1 e').resolve_left two_ne_zero
  have e : J * T - T * J = J * P - (J * J + 1) * T * J := by
    rw [hPdef]; noncomm_ring
  rw [hP0, h1] at e
  simpa [sub_eq_zero] using e

private lemma cm_of_commute_near {g : ℕ} (J₀ : Mat g ℝ) : ∃ V ∈ nhds (J₀, J₀),
    ∀ τ₁ ∈ siegel g, ∀ t : Mat g ℚ, IsSymplecticLie t → (cx τ₁, toR t) ∈ V →
      cx τ₁ * toR t = toR t * cx τ₁ → IsCMPoint₂ τ₁ := by
  let _ : NormedRing (Mat g ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Mat g ℝ) := Matrix.linftyOpNormedAlgebra
  refine ⟨{p | ‖p.1 * (p.1 - p.2)‖ < 1}, ?_, ?_⟩
  · apply IsOpen.mem_nhds
    · exact isOpen_lt (by fun_prop) continuous_const
    · simp
  intro τ₁ hτ₁ t ht hV hc
  refine ⟨hτ₁, t, ht, fun A _ hAt => ?_⟩
  set J := cx τ₁ with hJdef
  set T := toR t with hTdef
  set B := toR A with hBdef
  have hJJ : J * J = -1 := ((L1_holds g).1 τ₁ hτ₁).1
  have hBT : B * T = T * B := by
    have h1 : (A * t).map (Rat.castHom ℝ) = B * T := Matrix.map_mul
    have h2 : (t * A).map (Rat.castHom ℝ) = T * B := Matrix.map_mul
    rw [← h1, ← h2, hAt]
  set P := B + J * B * J with hPdef
  set E := J * (J - T) with hEdef
  have hJBJ : J * B * J * T = T * (J * B * J) := by
    calc J * B * J * T = J * B * (J * T) := by noncomm_ring
      _ = J * B * (T * J) := by rw [hc]
      _ = J * (B * T) * J := by noncomm_ring
      _ = J * (T * B) * J := by rw [hBT]
      _ = (J * T) * B * J := by noncomm_ring
      _ = (T * J) * B * J := by rw [hc]
      _ = T * (J * B * J) := by noncomm_ring
  have hPT : P * T = T * P := by
    rw [hPdef, add_mul, mul_add, hBT, hJBJ]
  have hJP : J * P = -(P * J) := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPdef]; noncomm_ring
      _ = -(B * J + J * B * (J * J)) := by rw [hJJ]; noncomm_ring
      _ = -(P * J) := by rw [hPdef]; noncomm_ring
  have hkey : P * E + E * P = -((2 : ℝ) • P) := by
    calc P * E + E * P = P * (J * J) + (J * J) * P - (P * J * T + J * (T * P)) := by
          rw [hEdef]; noncomm_ring
      _ = P * (J * J) + (J * J) * P - (P * J * T + (J * P) * T) := by rw [← hPT]; noncomm_ring
      _ = -((2 : ℝ) • P) := by rw [hJJ, hJP, two_smul]; noncomm_ring
  have hE : ‖E‖ < 1 := hV
  have hnorm : 2 * ‖P‖ ≤ 2 * ‖E‖ * ‖P‖ := by
    have h1 : ‖(2 : ℝ) • P‖ = 2 * ‖P‖ := by rw [norm_smul]; norm_num
    have h2 : ‖P * E + E * P‖ ≤ ‖P‖ * ‖E‖ + ‖E‖ * ‖P‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    rw [hkey, norm_neg, h1] at h2
    linarith
  have hP0 : P = 0 := by
    have hPn : ‖P‖ = 0 := by
      have := norm_nonneg P
      nlinarith [norm_nonneg E]
    exact norm_eq_zero.1 hPn
  have h3 : J * P = J * B - B * J := by
    calc J * P = J * B + (J * J) * B * J := by rw [hPdef]; noncomm_ring
      _ = J * B - B * J := by rw [hJJ]; noncomm_ring
  have h4 : J * B - B * J = 0 := by rw [← h3, hP0, mul_zero]
  exact sub_eq_zero.1 h4

private lemma exists_compact_chart {g : ℕ} {𝔥 : Lie g} {τ₀ : Pt g} (hN : Nor 𝔥 τ₀)
    (U : Set (Pt g)) (hU : U ∈ nhds τ₀) : ∃ K B : Set (Pt g), IsCompact K ∧ IsCompact B ∧
      τ₀ ∈ K ∧ τ₀ ∉ B ∧ B ⊆ K ∧ K ⊆ U ∩ ws 𝔥 τ₀ ∧
      ∀ τ ∈ K \ B, K ∈ nhdsWithin τ (ws 𝔥 τ₀) := by
  let _ : NormedAddCommGroup (Pt g) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℂ (Pt g) := Matrix.normedSpace
  have _ : ProperSpace (Pt g) := FiniteDimensional.proper ℂ (Pt g)
  have hs₀ : τ₀ ∈ siegel g := hN.1
  obtain ⟨hco, hunco, hco₀, -, ⟨O, hO, hdisc⟩, hcoc, huncoc⟩ := L6_holds g τ₀ hs₀
  have hslice : ∀ s, s ∈ slice 𝔥 τ₀ ↔ s.IsSymm ∧ sliceRealPart τ₀ s ∈ rs 𝔥 :=
    ((L7_holds g τ₀ hs₀).2.2.2 𝔥 hN).1
  have hws : ∀ τ ∈ siegel g, τ ∈ ws 𝔥 τ₀ ↔ co τ₀ τ ∈ slice 𝔥 τ₀ := L8_holds g 𝔥 τ₀ hN
  have h0disc : (0 : Pt g) ∈ disc τ₀ := hco₀ ▸ (hco τ₀ hs₀).1
  have hunco₀ : siegelChartInverse τ₀ 0 = τ₀ := by
    have := (hco τ₀ hs₀).2
    rwa [hco₀] at this
  have h0O : (0 : Pt g) ∈ O := by
    rw [hdisc] at h0disc
    exact h0disc.1
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hO 0 h0O
  have hpre : siegelChartInverse τ₀ ⁻¹' U ∈ nhdsWithin (0 : Pt g) (disc τ₀) :=
    (huncoc 0 h0disc).preimage_mem_nhdsWithin (hunco₀.symm ▸ hU)
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  set r := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂
    rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂
    rw [hr]; linarith
  set S : Set (Pt g) := (slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.closedBall 0 r with hS
  have hSdisc : S ⊆ disc τ₀ := by
    intro s hs
    rw [hdisc]
    refine ⟨hball₁ ?_, ((hslice s).1 hs.1).1⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₁
  have hclosed : IsClosed (slice 𝔥 τ₀ : Set (Pt g)) := Submodule.closed_of_finiteDimensional _
  have hSc : IsCompact S := (isCompact_closedBall 0 r).inter_left hclosed
  have hsph : (slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r ⊆ S :=
    Set.inter_subset_inter_right _ Metric.sphere_subset_closedBall
  have hSpc : IsCompact ((slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r) :=
    (isCompact_sphere 0 r).inter_left hclosed
  refine ⟨siegelChartInverse τ₀ '' S, siegelChartInverse τ₀ '' ((slice 𝔥 τ₀ : Set (Pt g)) ∩ Metric.sphere 0 r),
    hSc.image_of_continuousOn (huncoc.mono hSdisc),
    hSpc.image_of_continuousOn (huncoc.mono (hsph.trans hSdisc)), ?_, ?_,
    Set.image_mono hsph, ?_, ?_⟩
  · refine ⟨0, ⟨(slice 𝔥 τ₀).zero_mem, Metric.mem_closedBall_self hr0.le⟩, hunco₀⟩
  · rintro ⟨s, hs, hseq⟩
    have hsd := hSdisc (hsph hs)
    have h1 : co τ₀ (siegelChartInverse τ₀ s) = s := (hunco s hsd).2.1
    rw [hseq, hco₀] at h1
    have h2 := Metric.mem_sphere.1 hs.2
    rw [← h1, dist_self] at h2
    linarith
  · rintro _ ⟨s, hs, rfl⟩
    have hsd := hSdisc hs
    obtain ⟨hsieg, hcs, -⟩ := hunco s hsd
    refine ⟨hball₂ ⟨?_, hsd⟩, ?_⟩
    · rw [Metric.mem_ball]
      exact lt_of_le_of_lt (Metric.mem_closedBall.1 hs.2) hr₂
    · rw [hws _ hsieg, hcs]
      exact hs.1
  · rintro τ ⟨⟨s, hs, rfl⟩, hnot⟩
    have hsd := hSdisc hs
    obtain ⟨hsieg, hcs, -⟩ := hunco s hsd
    have hlt : dist s 0 < r := by
      rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hs.2) with h | h
      · exact h
      · exact absurd ⟨s, ⟨hs.1, Metric.mem_sphere.2 h⟩, rfl⟩ hnot
    have hcw : ContinuousWithinAt (co τ₀) (siegel g) (siegelChartInverse τ₀ s) := hcoc _ hsieg
    have hmem : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (siegelChartInverse τ₀ s) (siegel g) :=
      hcw.preimage_mem_nhdsWithin (Metric.isOpen_ball.mem_nhds (by rwa [hcs, Metric.mem_ball]))
    have hmem' : co τ₀ ⁻¹' Metric.ball 0 r ∈ nhdsWithin (siegelChartInverse τ₀ s) (ws 𝔥 τ₀) :=
      nhdsWithin_mono _ (fun x hx => hx.1) hmem
    refine Filter.mem_of_superset (Filter.inter_mem hmem' self_mem_nhdsWithin) ?_
    rintro τ' ⟨hb, hw⟩
    refine ⟨co τ₀ τ', ⟨(hws τ' hw.1).1 hw, Metric.ball_subset_closedBall hb⟩, (hco τ' hw.1).2⟩

private lemma eventually_trace_close {g : ℕ} (K : Set (Pt g)) (hK : IsCompact K)
    (hKs : K ⊆ siegel g) (J₀ : Mat g ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in nhds J₀, ∀ τ ∈ K, |(t * cx τ).trace - (J₀ * cx τ).trace| < ε := by
  have hC : IsCompact (cx '' K) :=
    hK.image_of_continuousOn ((L1_holds g).2.2.1.mono hKs)
  have hP : ∀ M ∈ cx '' K, ∀ᶠ z : Mat g ℝ × Mat g ℝ in nhds (J₀, M),
      |(z.1 * z.2).trace - (J₀ * z.2).trace| < ε := by
    intro M _
    have hcont : Continuous fun z : Mat g ℝ × Mat g ℝ => |(z.1 * z.2).trace - (J₀ * z.2).trace| :=
      ((continuous_fst.matrix_mul continuous_snd).matrix_trace.sub
        (continuous_const.matrix_mul continuous_snd).matrix_trace).abs
    exact hcont.continuousAt.eventually (gt_mem_nhds (by simpa using hε))
  filter_upwards [hC.eventually_forall_of_forall_eventually
    (P := fun t M => |(t * M).trace - (J₀ * M).trace| < ε) hP] with t ht τ hτ
  exact ht (cx τ) ⟨τ, hτ, rfl⟩

theorem cmPointsDense_holds : CMPointsDense := by
  intro g 𝔥 τ₀ hA
  have h11 := (specialDomainsAdmissible_holds g τ₀).2.1 𝔥 hA
  have hN₀ : Nor 𝔥 τ₀ := h11.1
  rw [h11.2.1]
  have h9 := L9_holds g 𝔥 τ₀ hN₀
  have hs₀ : τ₀ ∈ siegel g := hA.1
  have hcont : ContinuousOn (cx (g := g)) (siegel g) := (L1_holds g).2.2.1
  have hsq : ∀ τ ∈ siegel g, cx τ * cx τ = -1 := fun τ hτ => ((L1_holds g).1 τ hτ).1
  have htr₀ : -(cx τ₀ * cx τ₀).trace = (2 * g : ℝ) := by
    rw [hsq τ₀ hs₀, Matrix.trace_neg, Matrix.trace_one]
    simp [two_mul]
  obtain ⟨V, hV, hCM⟩ := cm_of_commute_near (cx τ₀)
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 hV
  have hU₁ : cx ⁻¹' W₁ ∈ nhdsWithin τ₀ (siegel g) := hcont τ₀ hs₀ hW₁
  obtain ⟨U₁, hU₁n, hU₁s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU₁
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨K, B, hK, hB, h₀K, h₀B, hBK, hKU, hKint⟩ :=
    exists_compact_chart hN₀ (U ∩ U₁) (Filter.inter_mem hU hU₁n)
  have hKs : K ⊆ siegel g := fun x hx => (hKU hx).2.1
  have hf : ∀ M : Mat g ℝ, Continuous fun N : Mat g ℝ => -(M * N).trace := fun M =>
    (continuous_const.matrix_mul continuous_id).matrix_trace.neg
  obtain ⟨δ, hδ, hδB⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ B, (2 * g : ℝ) + δ ≤ -(cx τ₀ * cx τ).trace := by
    rcases B.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨τb, hτb, hmin⟩ :=
        hB.exists_isMinOn h ((hf (cx τ₀)).comp_continuousOn (hcont.mono (hBK.trans hKs)))
      have hne : τb ≠ τ₀ := fun h => h₀B (h ▸ hτb)
      have hlt := TraceForm.two_mul_lt_neg_trace τ₀ τb hs₀ (hKs (hBK hτb)) hne
      refine ⟨-(cx τ₀ * cx τb).trace - 2 * g, by linarith, fun τ hτ => ?_⟩
      have := isMinOn_iff.1 hmin τ hτ
      simp only [Function.comp] at this
      linarith
  have hE := eventually_trace_close K hK hKs (cx τ₀) (δ / 2) (by linarith)
  have hcl := ((L3_holds g).2.2 𝔥).2.2.2.2 hA.2.2
  rw [mem_closure_iff_nhds] at hcl
  obtain ⟨t', ⟨hE', hW₂'⟩, t, ht, rfl⟩ := hcl _ (Filter.inter_mem hE hW₂)
  obtain ⟨τ₁, hτ₁K, hmin⟩ :=
    hK.exists_isMinOn ⟨τ₀, h₀K⟩ ((hf (toR t)).comp_continuousOn (hcont.mono hKs))
  have hmin' : ∀ τ ∈ K, -(toR t * cx τ₁).trace ≤ -(toR t * cx τ).trace := fun τ hτ => by
    simpa [Function.comp] using isMinOn_iff.1 hmin τ hτ
  have hτ₁B : τ₁ ∉ B := by
    intro hb
    have h1 := hmin' τ₀ h₀K
    have h2 := abs_lt.1 (hE' τ₁ hτ₁K)
    have h3 := abs_lt.1 (hE' τ₀ h₀K)
    have h4 := hδB τ₁ hb
    linarith [h2.1, h2.2, h3.1, h3.2]
  have hws₁ : τ₁ ∈ ws 𝔥 τ₀ := (hKU hτ₁K).2
  have hs₁ : τ₁ ∈ siegel g := hws₁.1
  obtain ⟨hN₁, hws_eq, -⟩ := h9.2.1 τ₁ hws₁
  have hloc : ∀ᶠ τ in nhdsWithin τ₁ (ws 𝔥 τ₁),
      -(toR t * cx τ₁).trace ≤ -(toR t * cx τ).trace := by
    rw [hws_eq]
    exact Filter.mem_of_superset (hKint τ₁ ⟨hτ₁K, hτ₁B⟩) fun τ hτ => hmin' τ hτ
  have hcomm := commute_of_trace_eq_zero 𝔥 τ₁ t hN₁ ht
    (trace_mul_eq_zero_of_localMin 𝔥 τ₁ t hN₁ hloc)
  exact ⟨τ₁, (hKU hτ₁K).1.1, hws₁,
    hCM τ₁ hs₁ t (hA.2.1 t ht) (hW ⟨hU₁s ⟨(hKU hτ₁K).1.2, hs₁⟩, hW₂'⟩) hcomm⟩

end SiegelZilberPink
