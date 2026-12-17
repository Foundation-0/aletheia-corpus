/- Reading edition
Expresses Lie subalgebra normalizer membership through commutators and characterizes
matrices commuting with or normalizing an endomorphism algebra through decompositions
modulo a commutant.
-/

import P.MixedShimura.A.ArithmeticBoundsForMixedLieData
import P.Siegel.T.ThetaDualLatticeBound

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds
open Matrix Complex NumberField Siegel2 Siegel2.ThetaAndLieBounds
open ThetaMatrixArithmetic (logDeriv2 normSq2 augmentedCoords ArithmeticCompatibleForms Std IntLatticeEnd)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem commutator_mem3 (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem mem_normalizer_iff_commutator (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem mem_lieSpan_iff_exists_decomposition (m1 : LieBlockAlgebraStatement) (hPullCompat : MumfordTateAlgebraStatement) (A : MatrixFamily (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : MatrixFamily (g + r) ℚ | IsParabolicInfinitesimal A} ↔
    ∃ c a v S, IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = toSubmodule2 c a v S := by
  obtain ⟨𝔭, h, -⟩ := (hPullCompat g r).2.1
  rw [show {A : MatrixFamily (g + r) ℚ | IsParabolicInfinitesimal A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem mem_commutant_iff_commute (f : Frame) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (a : MatrixFamily g ℚ) : a ∈ IntLatticeEnd (-hcLe2 τ) ↔ ∀ m ∈ Siegel2.partner τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.existsSubspace g).2.2.2.2 τ hτ
  obtain ⟨𝔷, hZMem, hZEq⟩ := (f.existsSubspace g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at hZMem hZEq
  simp only [IntLatticeEnd, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← hZMem]
  exact ⟨fun h => le 𝔷 ((hZEq _).2 h), fun h => (hZEq _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem normalizes_iff_exists_decomp (f : Frame) {τ : CoordinateFamily g} {𝔩} (h : IsOptimalLieSubalgebra 𝔩 τ) (a : MatrixFamily g ℚ) :
    (∀ m ∈ Siegel2.partner τ, a * m - m * a ∈ Siegel2.partner τ) ↔ ∃ b ∈ 𝔩, a - b ∈ IntLatticeEnd (-hcLe2 τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.existsSubspace g).2.2.2.2 τ hτ
  have en := mem_commutant_iff_commute f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.hFrameSpec2 g τ).2.1 _ am).1
    obtain ⟨N, hNSpec, D⟩ := (f.polyBounds g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := ThetaMatrixArithmetic.exists_integral_matrix_multiple a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (Siegel2.partner τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ Siegel2.partner τ, ((a - ((N : ℚ) * e)⁻¹ • intToRat B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show intToRat z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • intToRat B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.hDoubleG f.hOneLeL4 f.estimates4 f.existsSubspace f.polyBounds f.hEnergy4 f.lift_spec4 f.hFrameSpec2 g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := trace_form_nondegenerate f.polyBounds no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (commutator_mem3 _ hc hm)) fun y hy => (T.trace_commutator_mul2 _ _ _).trans (o _ (commutator_mem3 _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert commutator_mem3 _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem height_bound2 (x : Ext) : SplitNormalizerDescription := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, hPullCompat, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl hMem A
  have mem := ((m1 g r).2.2.2 true _ _ _ hMem).1
  have hRatSpec := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, mem_lieSpan_iff_exists_decomposition m1 hPullCompat, mem_normalizer_iff_commutator]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, hV, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, hMem.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ Siegel2.partner τ, ∀ w ∈ U, a * m - m * a ∈ Siegel2.partner τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        scaledBoxBudget v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, hRatSpec _ _ _ _ _ _ _ _ sp (hMem.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [scaledBoxBudget] using h2), e, sp,
      (normalizes_iff_exists_decomp f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, hRatSpec _ _ _ _ _ _ _ _ sp (hMem.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (normalizes_iff_exists_decomp f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (hMem.2.2.1 m hm v hV)) (U.smul_mem _ hV)) (U.smul_mem _ hw), _, sub_mem (add_mem (hMem.2.2.2 v hV w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end MixedShimura2.MixedArithmeticBounds
