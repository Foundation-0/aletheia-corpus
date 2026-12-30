import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part06
import ZilberPink.Siegel.AxSchanuel.Assembly.TautologicalPeriodMap
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem IndOn.comp_inj {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : IndOn D a) {φ : d' → d}
    (hφ : Function.Injective φ) : IndOn D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem AlgOn.of_comp_inj {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : AlgOn D (fun w k => a w (φ k)) f) : AlgOn D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold evP at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem conn_of_parts_holds : ThetaConnectionExistsOfParts := by
  intro lvl j2 j2g m1d m1w m2 m3 m7 m6b m6c g M 𝒯 hL c₀ v1 hv h0
  obtain ⟨L₁, W, hL1, hW, hdet, hlaw⟩ := m1d g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 hv h0
  obtain ⟨M₀, hM0, hlev⟩ := lvl g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos hM0 hL1
  obtain ⟨𝒯', hL'⟩ := hlev (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : LevelCharacteristic g M → LevelCharacteristic g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have hup : ∀ τ c, thetaNull₂ (M * (M₀ * L₁)) τ (up c) = thetaNull₂ M τ c := fun τ c => by
    unfold thetaNull₂
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.chi _ hv
  obtain ⟨U, hU⟩ := m2 g _ 𝒯' hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := m3 g M 𝒯 hL c₀ v1 hv h0
  obtain ⟨𝓜, hM, hmod, hinv⟩ := m7 g _ 𝒯' hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := m1w g _ 𝒯' hL'
  obtain ⟨hΓ, hΩ, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = ratio M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [thetaAffineCoord, Option.elim, ratio, hup]
  have hmem : ∀ v ∈ U.Ω, v ∈ HS g ∧ thetaNull₂ M (sym v) c₀ ≠ 0 := fun v h => by
    rw [hΩ] at h
    exact ⟨h.1, hup _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [hΩ]
    exact ⟨hv, by rw [hup]; exact h0, hχ⟩
  simp only [hup] at hinv
  obtain ⟨X, G, hF⟩ := m6b g _ U _ 𝓜 hM v1 hv1 (fun v => (thetaNull₂ M (sym v) c₀)⁻¹ • W v)
    (fun v => (thetaNull₂ M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (hmod _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hdet)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ stab g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := hlaw γ ((hB.cong γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v hv => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v hv
      have h3 := (hmem _ (U.stable γ hγ v hv).1).2
      have h4 : thetaNull₂ M (sym v) c₀ • W (actV γ v) =
        (ε * thetaNull₂ M (sym (actV γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (actV γ v) = (thetaNull₂ M (sym v) c₀)⁻¹ • thetaNull₂ M (sym v) c₀ • W (actV γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [hup, hup, ← ((j2g g v).2 γ (U.detDenominatorNeZero γ hγ v hv)).2.1] at h5
        have h6 := U.detDenominatorNeZero γ hγ v hv
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := m6c g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem anti_eq {g : ℕ} (τ : Pt g) : anti τ = pp (SiegelComplexStructure τ) := by
  unfold anti pp
  rw [add_comm]
  rfl

theorem card_le_of_rk {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : GermAlgebraicallyIndependent 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : RkLe r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem axSchanuel_implication : AS_of := by
  intro lvl j2 a1d t3 conn asu g
  classical
  obtain ⟨M₀, hM0, hlev⟩ := lvl g
  refine ⟨M₀, hM0, fun M hM hd τ c₀ ⟨hol, hs, t1, ht1, hne⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := hlev M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangleCoords (τ t)) = τ t := fun t ht => (j2 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, upperTriangleCoords (τ t) ∈ HS g := fun t ht => by
    show sym _ ∈ siegel g
    rw [hsym t ht]
    exact hs t ht
  have hJ : ∀ t ∈ ball (0 : ℂ) 1, SiegelComplexStructureOfCoords (upperTriangleCoords (τ t)) = cx (τ t) := fun t ht => by
    unfold SiegelComplexStructureOfCoords
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => upperTriangleCoords (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hol p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (upperTriangleCoords (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hsp, hnor, hev, s, hind, hdim⟩ := asu g _ U (fun t => upperTriangleCoords (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht1
    exact hne (by rw [← hsym _ ht1, ← hsym _ hz]; exact congrArg sym this))
  have h3 := t3 g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hnor (a1d g 𝔫).1 hev
  refine ⟨𝔫, ⟨hs 0 hz, hsp, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hJ 0 hz]
    exact hnor _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hJ 0 hz, ← hJ t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_rk s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_rk s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (SiegelComplexStructureOfCoords (upperTriangleCoords (τ 0))) = anti (τ 0) := by rw [anti_eq, SiegelComplexStructureOfCoords, hsym 0 hz]
    unfold md rs
    rw [← h5]
    beta_reduce at hdim
    omega

end SiegelZilberPink.AxSchanuelOnArc
