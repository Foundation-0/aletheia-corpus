/- Reading edition
Defines bundled configuration data, encodes its coefficients and bounds their height. Uses
ultrafilter limits to preserve asymptotic estimates under extension and finally derives a
uniform parameter bound.
-/

import P.SurfaceInequalities.P.ParameterSetWeightsAndVolume
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

open NumberField

structure UniformBoundInstance (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F Qbar]
  [i₃ : Field K]
  [i₄ : Algebra Qbar K]
  [i₅ : IsCurveFunctionField Qbar K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [algQBar : Algebra E Qbar]
  C : GaloisEquivariantPlaneModel F K n
  X : Frame Qbar K
  b : Fin s → Qbar
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → Qbar
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) Qbar
  q : Fin g → Qbar
  (h V y l : ℝ)
  fixed : IsNormalizedFrameData g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  tower_submodules_polynomial_directions : IsTangentCondition p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ auxiliaryWeights n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : AuxiliaryFrameData Qbar K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.IsWellFormed →
        D.toAuxiliaryCoordinates.HasEntriesIn (algebraMap E Qbar).fieldRange ∧ (HasFinitePlaceSupport T (fun v => D.toAuxiliaryCoordinates.volumeDeficit2 J v) →
          T.total_layout_size_le (fun v => D.toAuxiliaryCoordinates.volumeDeficit2 J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] UniformBoundInstance.i₁ UniformBoundInstance.i₂ UniformBoundInstance.i₃ UniformBoundInstance.i₄ UniformBoundInstance.i₅ UniformBoundInstance.i₆ UniformBoundInstance.i₇ UniformBoundInstance.algQBar

abbrev AuxiliaryCoordinateIndex (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × auxiliaryWeights n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def UniformBoundInstance.a (c : UniformBoundInstance g n n₀ n₁ N L₁ J m s r n' A₀ p) : AuxiliaryCoordinateIndex g n n₀ n₁ s r → Qbar :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem UniformBoundInstance.height_coeffs_le_bound (hp : TangentFrame.PlaceProperties) (hj : HeightBoundOfCoordinateBounds) (hA : 0 ≤ A₀) (c : UniformBoundInstance g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (AuxiliaryCoordinateIndex g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (height_nonneg25 hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := height_nonneg25 hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (height_singleton_le hp (fun t => c.C.G.coeff (box t)) t).trans (coeff_height_nonneg_le hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((height_singleton_le hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((height_singleton_le hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((height_singleton_le hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((height_singleton_le hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem eventually_le_of_height_error (sp : HasBoundedFibers.BoxEstimates) (ta : DerivationDependence) (admissibleSpec : AdmissibleSpecialization2) (hTripleIdx : EventualGlobalHeightLowerBound) (hUpper43 : NormalizedFrameDescent) (bu : ExistsAuxiliaryFrameData) {A : ℕ}
    (hn : LocalSpreadGain g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → UniformBoundInstance g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.construct2 ℕ U Qbar (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (AuxiliaryCoordinateIndex g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.coeff_bounds2)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := exists_box_eq μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IsCurveFunctionField.isAlgClosed2 F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ auxiliaryWeights n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ auxiliaryWeights n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := hUpper43 ℕ U k₀ F₀ Qbar _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨sigma, hσ⟩ := sp.slot_optional_label_card_le ℕ U k₀ F₀ Qbar _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (vanishing_weights_of_index_le hf.card m).1 ((vanishing_weights_of_index_le hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.eventually_map_zero2).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.eventually_map_zero2.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : AuxiliaryFrameData k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with hDAux
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => EventuallyGeneratingHom.linearCombinations hl _ _
  have key : ∀ᶠ i in U, (D₀.toAuxiliaryCoordinates.map (φ i)).HasEntriesIn (algebraMap (c i).E Qbar).fieldRange ∧
      (HasFinitePlaceSupport (c i).T (fun v => (D₀.toAuxiliaryCoordinates.map (φ i)).volumeDeficit2 J v) → (c i).T.total_layout_size_le (fun v => (D₀.toAuxiliaryCoordinates.map (φ i)).volumeDeficit2 J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [admissibleSpec ℕ U k₀ F₀ Qbar _ φ Φ hl X₀ (fun i => (c i).X) sigma (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, hBound118⟩ := (D₀.push (c i).X (φ i) (Φ i) (sigma i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← hBound118]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => sigma i (Q j))
      (fun j => sigma i (Q' j)) (fun j => sigma i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : IsTangentCondition p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ Qbar U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).tower_submodules_polynomial_directions)
  obtain ⟨C, Z, hDataZ, hC⟩ := hTripleIdx ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (AuxiliaryCoordinates2.eventually_member_of_map hl.const (fun i => (algebraMap (c i).E Qbar).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.mem_eventualComap_iff _ x).mp (hDataZ hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, hBound118⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at hBound118
  linarith

theorem finish (hp : TangentFrame.PlaceProperties) (sp : HasBoundedFibers.BoxEstimates) (ta : DerivationDependence) (admissibleSpec : AdmissibleSpecialization2) (hTripleIdx : EventualGlobalHeightLowerBound) (hSerre : HeightBoundOfCoordinateBounds)
    (hVolumeIneq : GlobalVolumeInequality) (hUpper43 : NormalizedFrameDescent) (bu : ExistsAuxiliaryFrameData) (integerSteps2 : FiniteFieldOfDefinitionForAuxiliaryData) : UniformParameterBound := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : UniformBoundInstance g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (AuxiliaryCoordinateIndex g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have hKappaNonneg : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := eventually_le_of_height_error sp ta admissibleSpec hTripleIdx hUpper43 bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (eventually_ge_hyperfilter C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).height_coeffs_le_bound hp hSerre hA
    rw [← mul_assoc, ← hκ] at h5
    have hBound118 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f hfSpec => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have hDimBound : IsSectionBasis X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim Qbar K X m (hf.genus2 ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hfSpec⟩
    rw [Set.finrank, hfSpec, h3 hm, hf.genus2, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := integerSteps2 Qbar K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (vanishing_weights_of_index_le hf.card m).1
    ((vanishing_weights_of_index_le hf.card m).2 _ hL) f f₁ hDimBound hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l hDataZ hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.total_layout_size_le y, T.total_layout_size_le l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E Qbar).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD hDCompat
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E Qbar).fieldRange (fun a ha => hDataZ a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD hDCompat
    subst hD
    have h4 := hVolumeIneq E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l hDCompat
      le_rfl hDimBound hV (fun a ha => hDataZ a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData.IsAdmissible9
