import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.CoreEmbedding
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Statements
import AbelianVarieties.IsogenyEstimate.Lifting.Statements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.LegendreCurve.TorsionIntegrality
import AbelianVarieties.IsogenyEstimate.Lifting.Lift
import AbelianVarieties.IsogenyEstimate.Assembly.VeluMap
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.HeightsAndPlaces
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.RadicalNormSums

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.PlaceAboveOnePrime

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem finitePlaceAbs_int_eq_one {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (hpw : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.finitePlaceAbs w (m : F) = 1 := by
  obtain ⟨_, _, _, hA4, hA5, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds F w
  refine le_antisymm (hA4 m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((hA5 p hp hpw).2 m).mp ((hA4 m).2.mpr hlt)

theorem prime_mem_down {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (w0 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.finitePlaceAbs w (φ x) = Core.finitePlaceAbs w0 x ^ c) (p : ℕ) (hpw : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ w0.asIdeal := by
  obtain ⟨_, _, _, hA4, _, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds F w
  obtain ⟨_, _, _, hB4, _, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds E w0
  have h1 : Core.finitePlaceAbs w (p : F) < 1 := by
    have := ((hA4 (p : ℤ)).2).mp (by simpa using hpw)
    simpa using this
  have h2 : Core.finitePlaceAbs w0 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra hge
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hge)))
  have := ((hB4 (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem place_package (hPD : G.PlaceDown)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (y0 : Fin 5 → E) (lL x1 y1 : L) (h : (Leg lL).toAffine.Nonsingular x1 y1)
    (N : ℕ) (hN : 5 ≤ N) (hord : addOrderOf (Point.some x1 y1 h) = N)
    (hy : ∀ i, ι (y0 i) = vel lL (AddSubgroup.zmultiples (Point.some x1 y1 h)) i)
    (p : ℕ) (hp : p.Prime) (hp6 : ¬ p ∣ 6 * N) (Mk : ℕ) (hMp : Mk < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (hpw : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : Cong w lL (s lL)) (hin : ∀ a : L, Core.finitePlaceAbs w a ≤ 1 → Core.finitePlaceAbs w (s a - a) < 1) :
    ∃ w0 : HeightOneSpectrum (𝓞 (EmbeddingCompositum₃ ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (EmbeddingCompositum₃ ι ((s : L →+* L).comp ι))) ∈ w0.asIdeal ∧
      Real.log p ≤ Real.log (Core.finitePlaceAbs w0 (EmbeddingCompositum₃.right ι ((s : L →+* L).comp ι) (y0 0) -
        EmbeddingCompositum₃.left ι ((s : L →+* L).comp ι) (y0 0)))⁻¹ ∧
      ∀ k ≤ Mk, Core.Taylor w0 (fun i => EmbeddingCompositum₃.left ι ((s : L →+* L).comp ι) (y0 i))
        (fun i => EmbeddingCompositum₃.right ι ((s : L →+* L).comp ι) (y0 i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 y1 h
  have hordS : addOrderOf (Point.some (φ x1) (φ y1) h') = N := by
    rw [← hm', addOrderOf_injective m hm, hord]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 y1 h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, hord]; omega)
  have hvs : ∀ i, vel (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1) h')) i =
      φ (vel lL (AddSubgroup.zmultiples (Point.some x1 y1 h)) i) := by
    intro i
    have := (IsogenyEstimate.F.veluCommutesFieldMap_holds L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 y1 h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have hp6' : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ h6 =>
    hp6 (by exact_mod_cast h6)
  have h2N : Core.finitePlaceAbs w (2 * (N : L)) = 1 := by
    have := finitePlaceAbs_int_eq_one w p hp hpw (2 * N) (fun hd => hp6 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.finitePlaceAbs w 3 = 1 := by
    have := finitePlaceAbs_int_eq_one w p hp hpw 3 (fun hd => hp6 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ Mk, Core.finitePlaceAbs w (k.factorial : L) = 1 := by
    intro k hk
    have := finitePlaceAbs_int_eq_one w p hp hpw (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.finitePlaceAbs w lL = 1 := hcong.2.1
  have h1l : Core.finitePlaceAbs w (1 - lL) = 1 := hcong.2.2.1
  have hsl : Core.finitePlaceAbs w (φ lL) = 1 := finitePlaceAbs_one_of_close w hl (hcong.2.2.2 : Core.finitePlaceAbs w (φ lL - lL) < 1)
  have h1sl : Core.finitePlaceAbs w (1 - s lL) = 1 := by
    refine finitePlaceAbs_one_of_close w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, finitePlaceAbs_neg]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds L w
  have hint := IsogenyEstimate.C.torsionCoordinatesIntegral_holds L O lL N (by omega) ((hO _).2.mpr h2N) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 y1 h) (by rw [← hord]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.finitePlaceAbs w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.finitePlaceAbs w y1 ≤ 1 := (hO y1).1.mp hint.2
  have hTay : ∀ k ≤ Mk, Core.Taylor w (vel lL (AddSubgroup.zmultiples (Point.some x1 y1 h)))
      (vel (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1) h'))) k := fun k hk =>
    IsogenyEstimate.L.L2_holds L w N k lL x1 y1 (φ lL) (φ x1) (φ y1) h h' hN hord hordS h2N h3 (hfac k hk)
      hl h1l hsl h1sl (hin x1 hx1) (hin y1 hy1) hs'
  obtain ⟨w0, c, hc, hwc⟩ := hPD (EmbeddingCompositum₃ ι τ) L (algebraMap (EmbeddingCompositum₃ ι τ) L) w
  have hyF : (fun i => algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.left ι τ (y0 i))) =
      vel lL (AddSubgroup.zmultiples (Point.some x1 y1 h)) := funext hy
  have hqF : (fun i => algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.right ι τ (y0 i))) =
      vel (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ y1) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have hT0 : ∀ k ≤ Mk, Core.Taylor w0 (fun i => EmbeddingCompositum₃.left ι τ (y0 i)) (fun i => EmbeddingCompositum₃.right ι τ (y0 i)) k :=
    fun k hk => IsogenyEstimate.G.TaylorDown_holds (EmbeddingCompositum₃ ι τ) L (algebraMap (EmbeddingCompositum₃ ι τ) L) w w0 c hc hwc _ _ k
      (by rw [hyF, hqF]; exact hTay k hk)
  have hmem := prime_mem_down (algebraMap (EmbeddingCompositum₃ ι τ) L) w w0 c hc hwc p hpw
  refine ⟨w0, hmem, ?_, hT0⟩
  set t := EmbeddingCompositum₃.right ι τ (y0 0) - EmbeddingCompositum₃.left ι τ (y0 0) with ht
  have hlt : Core.finitePlaceAbs w0 t < 1 := (hT0 0 (Nat.zero_le _)).2.2.1
  have hy00 : ι (y0 0) = lL := by rw [hy 0]; rfl
  have ht0 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (EmbeddingCompositum₃ ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.right ι τ (y0 0)) = s lL := by
      rw [← hy00]; rfl
    have e2 : algebraMap (EmbeddingCompositum₃ ι τ) L (EmbeddingCompositum₃.left ι τ (y0 0)) = lL := hy00
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, hB3, _, hB5, _⟩ := IsogenyEstimate.G.finitePlaceAbsFacts_holds (EmbeddingCompositum₃ ι τ) w0
  have hpN := (hB5 p hp hmem).1
  have htN := hB3 t hlt
  have hpos : 0 < Core.finitePlaceAbs w0 t := AbsoluteValue.pos _ ht0
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hNt : (Ideal.absNorm w0.asIdeal : ℝ) ≤ (Core.finitePlaceAbs w0 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact htN
  exact Real.log_le_log hp0 (hpN.trans hNt)

end

end IsogenyEstimate.F.PlaceAboveOnePrime
