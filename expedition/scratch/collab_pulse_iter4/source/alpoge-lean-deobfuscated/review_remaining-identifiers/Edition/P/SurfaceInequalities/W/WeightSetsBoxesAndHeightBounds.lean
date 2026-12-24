/- Reading edition
Collects basic lemmas for the main data. The five listed weights lie in the three-point
weight set, lattice points in a square box are hit by the box map, and coefficient heights
are nonnegative and bounded.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_three_point_weights (n₀ n₁ : ℕ) : 2 ∈ auxiliaryWeights n₀ n₁ ∧ n₀ ∈ auxiliaryWeights n₀ n₁ ∧ n₁ ∈ auxiliaryWeights n₀ n₁ ∧
    2 * n₀ + n₁ - 1 ∈ auxiliaryWeights n₀ n₁ ∧ 2 * n₀ + n₁ + 1 ∈ auxiliaryWeights n₀ n₁ := by simp [auxiliaryWeights]

theorem AuxiliaryFrameData.swap {S : AuxiliaryParameters2} (D : AuxiliaryFrameData k K S) (G : Fin S.g → ∀ w, Fin (dim S.g w) → K)
    (h : ∀ ν, ∀ w ∈ auxiliaryWeights S.n₀ S.n₁, G ν w = D.G ν w) (hD : D.IsWellFormed) :
    AuxiliaryFrameData.IsWellFormed { D with G := G } ∧ AuxiliaryFrameData.toAuxiliaryCoordinates { D with G := G } = D.toAuxiliaryCoordinates := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_three_point_weights S.n₀ S.n₁
  have hc : AuxiliaryFrameData.branchCoordinates { D with G := G } = D.branchCoordinates := by
    funext ν
    simp only [AuxiliaryFrameData.branchCoordinates, h ν _ h1, h ν _ h2, h ν _ h3, h ν _ h4, h ν _ h5]
  refine ⟨⟨hD.low, hD.genus2, hD.branch, hD.progressionPlaces, hD.vanishing_weights, fun ν => ⟨(hD.cell ν).1, ?_, fun w hw => ?_⟩, hD.basis,
    hD.unit⟩, ?_⟩
  · rw [hc]; exact (hD.cell ν).2.1
  · show IsSectionBasis D.X w (G ν w)
    rw [h ν w hw]; exact (hD.cell ν).2.2 w hw
  · simp only [AuxiliaryFrameData.toAuxiliaryCoordinates, hc]

theorem AuxiliaryCoordinates2.eventually_member_of_map {I k' : Type} [Field k'] {U : Filter I} {φ : I → k → k'} (h : EventuallyRingHom2 U (B := fun _ => k') φ)
    (E : I → Subfield k') {S : AuxiliaryParameters2} (z : AuxiliaryCoordinates2 k S) (hz : ∀ᶠ i in U, (z.map (φ i)).HasEntriesIn (E i)) :
    z.HasEntriesIn (h.eventualComap E) :=
  ⟨fun j => hz.mono fun _ x => x.1 j, fun a j => hz.mono fun _ x => x.2.1 a j, fun j => hz.mono fun _ x => x.2.2.1 j,
    fun j => hz.mono fun _ x => x.2.2.2.1 j, fun j => hz.mono fun _ x => x.2.2.2.2.1 j,
    fun a j => hz.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hz.mono fun _ x => x.2.2.2.2.2.2.1 a j, fun ν =>
    have hν := hz.mono fun _ x => x.2.2.2.2.2.2.2 ν
    ⟨hν.mono fun _ x => x.1, fun a j => hν.mono fun _ x => x.2.1 a j,
      fun a j => ⟨hν.mono fun _ x => (x.2.2.1 a j).1, hν.mono fun _ x => (x.2.2.1 a j).2⟩,
      fun a j => hν.mono fun _ x => x.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.1 a j,
      fun a j => hν.mono fun _ x => x.2.2.2.2.2.1 a j, fun a j => hν.mono fun _ x => x.2.2.2.2.2.2 a j⟩⟩

variable {g n₀ n₁ N L s : ℕ} {z : Fin 2 → K} {X : Frame k K} {b : Fin s → k} {e : ∀ w, Fin (dim g w) → K}

theorem IsNormalizedFrameData.top (h : IsNormalizedFrameData g n₀ n₁ N L z X b e) : IsNormalizedFrameData g n₀ n₁ N N z X b e :=
  ⟨h.low, h.genus2, h.x, h.branch, h.ne, ⟨h.vanishing_weights.1.trans h.vanishing_weights.2, le_rfl⟩, h.basis⟩

theorem IsNormalizedFrameData.mono (h : IsNormalizedFrameData g n₀ n₁ N L z X b e) {N' : ℕ} (hN : N ≤ N') : IsNormalizedFrameData g n₀ n₁ N' L z X b e := by
  obtain ⟨j, l, l', h1, h2, h3⟩ := h.x
  refine ⟨h.low, h.genus2, ⟨j, l, l', h1.trans hN, h2.trans hN, h3⟩, h.branch, h.ne, ⟨h.vanishing_weights.1, h.vanishing_weights.2.trans hN⟩,
    fun w hw => ⟨(h.basis w hw).1, ?_⟩⟩
  obtain ⟨J, h4, h5⟩ := (h.basis w hw).2
  exact ⟨J, fun j => ⟨(h4 j).1.trans ⟨hN, hN, hN⟩, (h4 j).2⟩, h5⟩

theorem IsNormalizedFrameData.card (h : IsNormalizedFrameData g n₀ n₁ N L z X b e) : indexWeight X + s ≤ N := by
  have := h.vanishing_weights.1.trans h.vanishing_weights.2
  omega

theorem vanishing_weights_of_index_le (h : indexWeight X + s ≤ N) (m : ℕ) : IsEvaluationBound X s m (N * m * N + N) ∧ ∀ L ≥ (N + 1) ^ 2, IsEvaluationBound X s 1 L := by
  have h1 : s * m * indexWeight X ≤ N * m * N := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (by omega)
  have h2 : s * indexWeight X ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨by unfold IsEvaluationBound; omega, fun L hL => ?_⟩
  unfold IsEvaluationBound
  nlinarith

def box {n : ℕ} (t : Fin (n + 1) × Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![t.1, t.2]

theorem exists_box_eq {n : ℕ} (m : Fin 2 →₀ ℕ) (h0 : m 0 ≤ n) (h1 : m 1 ≤ n) : ∃ t : Fin (n + 1) × Fin (n + 1), box t = m :=
  ⟨(⟨m 0, by omega⟩, ⟨m 1, by omega⟩), by ext j; fin_cases j <;> simp [box]⟩

theorem coeff_height_nonneg_le (hp : TangentFrame.PlaceProperties) {F K : Type} [Field F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n : ℕ}
    (C : GaloisEquivariantPlaneModel F K n) {κ : Type} [Finite κ] (μ : κ → Fin 2 →₀ ℕ) :
    0 ≤ ht (fun t => C.G.coeff (μ t)) ∧ ht (fun t => C.G.coeff (μ t)) ≤ C.H :=
  hp.part.1 _ _ _ _ fun t => by
    by_cases h : C.G.coeff (μ t) = 0
    · exact .inl h
    · exact .inr (.inr ⟨⟨μ t, MvPolynomial.mem_support_iff.mpr h⟩, rfl⟩)

theorem height_singleton_le (hp : TangentFrame.PlaceProperties) {κ : Type} [Finite κ] (a : κ → Qbar) (t : κ) : ht ![a t] ≤ ht a :=
  (hp.part.1 _ _ a _ fun j => .inr (.inr ⟨t, by fin_cases j; rfl⟩)).2

theorem height_nonneg25 (hp : TangentFrame.PlaceProperties) {κ : Type} [Finite κ] (a : κ → Qbar) : 0 ≤ ht a :=
  (hp.part.1 _ _ a a fun j => .inr (.inr ⟨j, rfl⟩)).1

theorem eventually_ge_hyperfilter (C : ℝ) : ∀ᶠ i : ℕ in (hyperfilter ℕ : Filter ℕ), C ≤ i :=
  (Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop C) :)

theorem EventuallyGeneratingHom.linearCombinations {I : Type} {U : Ultrafilter I} {k' : Type} {F : I → Type} [Field k'] [∀ i, Field (F i)]
    [∀ i, Algebra k' (F i)] {φ : I → k → k'} {Φ : ∀ i, K → F i} (h : EventuallyGeneratingHom U φ Φ) {r : ℕ} (c : Fin r → k)
    (f : Fin r → K) : ∀ᶠ i in U, Φ i (∑ j, c j • f j) = ∑ j, φ i (c j) • Φ i (f j) := by
  filter_upwards [h.hom.eventually_map_sum_mul Finset.univ (fun j => algebraMap k K (c j)) f,
    eventually_all.mpr fun j => h.comm (c j)] with i h1 h2
  simp only [Algebra.smul_def, h1, h2]

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
