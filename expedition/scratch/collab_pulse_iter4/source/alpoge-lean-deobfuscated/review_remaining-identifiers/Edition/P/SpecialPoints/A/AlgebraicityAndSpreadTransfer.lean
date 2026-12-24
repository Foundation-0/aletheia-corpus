/- Reading edition
Transfers bounded algebraicity and the spreading property along embeddings and
automorphisms, using that integer polynomials commute with intertwining matrices and with
rational to real coercion.
-/

import P.SpecialPoints.L.LocalApproximationCoreStatements
import P.PureShimura.R.ReductionSectionIntertwining

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.TorusRealizesGoodSet.PolynomialFiberBounds
open Matrix PureShimura2 PureShimura2.L PureShimura2.scaleFactor5.SpanProjection PureShimura2.SubdataAndModularForms PureShimura2.SubdataAndModularForms.A PureShimura2.ModularFunctionBounds PureShimura2.ModularFunctionBounds.GaloisTransferData
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat)

theorem aeval_intertwines2 {m n : ℕ} {A : SquareMatrix m ℚ} {B : SquareMatrix n ℚ} {ι : Matrix (Fin m) (Fin n) ℚ} (h : A * ι = ι * B) (P : Polynomial ℤ) :
    Polynomial.aeval A P * ι = ι * Polynomial.aeval B P := by
  induction P using Polynomial.induction_on with
  | C a => simp only [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  | add p q a b => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, a, b]
  | monomial k a e => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, Polynomial.aeval_X, Polynomial.aeval_X,
      Matrix.mul_assoc, h, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem aeval_real_square_matrix {n : ℕ} (T : SquareMatrix n ℚ) (P : Polynomial ℤ) : Polynomial.aeval (realSquareMatrix T) P = realSquareMatrix (Polynomial.aeval T P) :=
  let φ : SquareMatrix n ℚ →+* SquareMatrix n ℝ := (Rat.castHom ℝ).mapMatrix
  Polynomial.aeval_algHom_apply (⟨φ, fun a => by simp⟩ : SquareMatrix n ℚ →ₐ[ℤ] SquareMatrix n ℝ) T P
theorem bounded_annihilator_transfer : BoundedAnnihilatorTransfer := fun _ _ _ _ _ _ _ T b h c a => a.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, by
  rw [aeval_real_square_matrix, unique_of_compatible b (t := 0) (fun ω w => (aeval_intertwines2 (c ω w).symm P).symm) (fun _ _ => by simp)
    (by rw [aeval_intertwines2 h, k.2.2.2, Matrix.mul_zero, Matrix.zero_mul])]
  exact Matrix.map_zero _ Rat.cast_zero⟩

theorem translateWitt {D₀ D : Datum2} {b y y' t t' P P'} {π : Matrix (Fin D.n) (Fin D₀.n) ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
    (h1 : ∀ x, P' *ᵥ x = x → π *ᵥ s *ᵥ x = x ∧ P *ᵥ s *ᵥ x = s *ᵥ x ∧ (x ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ x = 0 → (s *ᵥ x) ⬝ᵥ killingMatrix2 D₀.L ℝ *ᵥ s *ᵥ x = 0))
    (h2 : ∀ v, ad D.L ℝ (π *ᵥ v) = π * ad D₀.L ℝ v * s) (h3 : ad D.L ℝ y' * π = π * ad D₀.L ℝ y) (h4 : t' * π = π * t)
    (h5 : ∀ u, hPolar D y' (π *ᵥ u) ≤ hPolar D₀ y u) (hEqAd : ∀ v x z, hPolar D y' (π *ᵥ (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z)) = hPolar D₀ y (ad D₀.L ℝ v *ᵥ s *ᵥ x - s *ᵥ z))
    (h : scaledIdealSubmodule b D₀ y t P) : scaledIdealSubmodule b D y' t' P' := fun W n w => by
  obtain ⟨_, ⟨u, rfl⟩, a1, a2, _, ⟨x, m, rfl⟩, a3, hA4⟩ := h (W.map s.mulVecLin)
    (fun z => n ((Submodule.eq_bot_iff _).2 fun x o => by rw [← (h1 x (w x o).1).1, show s *ᵥ x = 0 from z.le ⟨x, o, rfl⟩, mulVec_zero]))
    (by rintro _ ⟨x, o, rfl⟩; exact ⟨(h1 x (w x o).1).2.1, (h1 x (w x o).1).2.2 (w x o).2⟩)
  simp only [mulVecLin_apply] at a1 a2 a3 hA4
  refine ⟨π *ᵥ ad D₀.L ℝ y *ᵥ u, ⟨π *ᵥ u, by rw [mulVecLin_apply, mulVec_mulVec, h3, mulVec_mulVec]⟩,
    by rw [mulVec_mulVec _ t', h4, ← mulVec_mulVec, a1], (h5 _).trans a2, x, m, ((h1 x (w x m).1).1 ▸ h5 (s *ᵥ x) :).trans a3, fun z o => ?_⟩
  have := hA4 (s *ᵥ z) ⟨z, o, rfl⟩
  rwa [← hEqAd, mulVec_sub, (h1 z (w z o).1).1, mulVec_mulVec _ π, mulVec_mulVec x, ← h2] at this

theorem spread_transport_under_automorphism : SpreadTransportUnderAutomorphism := fun D b y t l P α a c p h => by
  have i : Is D.L D.L α α⁻¹ := ⟨mul_nonsing_inv _ a.1, a.2⟩
  have e : ∀ A, α⁻¹ * (α * A) = A := fun A => by rw [← mul_assoc, i.e', one_mul]
  have q := fun u => i.hPolar (m := D.mem) (m' := D.mem) y u
  refine ⟨⟨fun z => p.1 ?_, by rw [mul_assoc, mul_assoc α P α⁻¹, e, mul_assoc, ← mul_assoc P, p.2.1], fun x => ?_⟩,
    translateWitt (fun x k => ⟨i.symm.mulVec_mulVec_cancel2 x, ?_, fun z => ?_⟩) i.ad (i.h y).symm c (fun u => (q u).le) (fun _ _ _ => q _) h⟩
  · rw [← e P, ← mul_one (α * P), ← i.e', ← mul_assoc (α * P), z, zero_mul, mul_zero]
  · rw [← i.symm.mulVec_mulVec_cancel2 x, i.ad]
    simp only [mul_assoc, e]
    rw [← mul_assoc P, p.2.2, mul_assoc]
  · conv_rhs => rw [← k, mulVec_mulVec, mul_assoc, e, ← mulVec_mulVec]
  · rwa [← i.symm.killingMatrix2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose] at z

theorem bounded_witness_transfer : BoundedWitnessTransfer := fun D₀ D ι N Y c y t₀ t P s₀ s₁ b m E _ E' ⟨p2, hMid, p1⟩ h => by
  obtain ⟨r, e, s, p, -, -, S, k⟩ := transportModel s₀ s₁ b
  obtain ⟨r₀, f, q, f1, -⟩ := exists_orthogonal_projector_decomposition D₀
  obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
    (by rwa [← Finset.mul_sum, f1, mul_one])
  obtain ⟨a, u⟩ := (q j).2.2.2 P fun x => (p1 x).symm
  have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
    (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, hMid])
  obtain ⟨⟨i, g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (hNormLeR s₁).ne'))).1
  have hSi := hOrderAux (S i)
  refine ⟨e i, ⟨(p i).2.2.1, (p i).2.1, fun x => ((p i).1 x).symm⟩, translateWitt (π := e i * realMatrix ι) (s := s i) (fun x hx =>
    ⟨by rw [mulVec_mulVec, (S i).hOrderAux, hx], by rw [mulVec_mulVec, ← hSi, g, ← Matrix.mul_assoc, u'], fun hy => ?_⟩) (S i).ad ?_ ?_
    (fun v => (ProjectionRank.pairForm_pull_section (p i) (S i) y v).trans_le (ProjectionRank.pairForm_proj_le m (S i).pm.1 (S i).pm.2.1 v)) (fun v x w => ?_) h⟩
  · rw [killing_eq_trace_ad_mul, ← hx, ← (S i).hOrderAux, ← mulVec_mulVec, (S i).ad, ← Matrix.mul_assoc, trace_mul_comm] at hy
    have A := (S i).pm.1.ad (s i *ᵥ x)
    rw [mulVec_mulVec, hSi] at A
    exact (killing_eq_trace_ad_mul _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using hy))
  · rw [← Matrix.mul_assoc, (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, realMatrix_mul_ad_eq_ad_mul (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩]; rfl
  · change realMatrix t * _ = _ * realMatrix t₀
    rw [← Matrix.mul_assoc, ← slot_commute_rat E' (p i).1, Matrix.mul_assoc, Matrix.mul_assoc, ← ratMatrixToReal_mul, E, ratMatrixToReal_mul]
  · rw [ProjectionRank.pairForm_pull_section (p i) (S i), mulVec_sub, mulVec_mulVec _ (_ * _) (ad _ _ _), ← (S i).pm.1, ← mulVec_mulVec _ (ad _ _ _),
      mulVec_mulVec x (_ * _), mulVec_mulVec w, hSi]

end PureShimuraBounds2.TorusRealizesGoodSet.PolynomialFiberBounds
