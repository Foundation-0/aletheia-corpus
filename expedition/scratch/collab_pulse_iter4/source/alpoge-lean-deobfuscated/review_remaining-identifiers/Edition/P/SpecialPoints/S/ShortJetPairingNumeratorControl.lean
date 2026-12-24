/- Reading edition
Combines bounds for derivatives, row transitions and jet coordinates to obtain bounded
polynomial numerators for pairings of rows indexed by words of length at most three.
-/

import P.SpecialPoints.G.GenericValueArithmeticAndRowChanges

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds2.C.GenericValueBounds
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight
open MatrixGroup (AuxiliaryBounds AlgNumbers TorsionExponents)
open M (hCrossIntegral FrobeniusNorm HasBoundedModelData SubFamily AlgRelTransitivity)
theorem value_bound_of_polynomial_map {s : Sc} {j k : ℕ} {α β γ : Type} [FiniteCoords ℂ α] [FiniteCoords ℂ β] [FiniteCoords ℂ γ] {a : α} {u : β} (r1 : AlgRelTransitivity s.F) (f : β → γ)
    [h : polyQbar ℂ s (fun p : (α × β) × ℂ => f p.1.2) j] (hu : firstRadius ℂ (s.affineLineGrading k) a u) (l : j + 2 ≤ k := by omega) : firstRadius ℂ (s.affineLineGrading (k + 1)) a (f u) := fun x =>
  valClosure r1 (fun u t => t - FiniteCoords.e (K := ℂ) (f u) x) (h := Place2.sub2 (i := j) (j := j) (h := Place2.snd (h := Place2.id' (h := ⟨h.p.c⟩))) (h' := ⟨h.p.c, K.P.co h.p.h x⟩))
    hu (sub_self _) ⟨FiniteCoords.e (K := ℂ) (f u) x + 1, by simp⟩ (by omega) ()
theorem hTagRight {A : Type} [CommRing A] {N n : ℕ} {P : isChartPlace A N n} (ok : P.withinBounds) (i : Fin n) (r : Vec2 N A) :
    (of fun j => (P.d i ∘ r + r ᵥ* P.Γ i) ᵥ* P.c j) = (of fun j => r ᵥ* P.c j).map (P.d i) + (of fun j => r ᵥ* P.c j) * P.Γ i +
      (P.Γ i)ᵀ * of fun j => r ᵥ* P.c j := Matrix.ext fun j => congrFun <| by
  have a : P.d i ∘ (r ᵥ* P.c j) = (P.d i ∘ r) ᵥ* P.c j + r ᵥ* (P.c j).map (P.d i) := funext fun k => by
    simp [vecMul, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
  have b : (P.Γ i)ᵀ j ᵥ* (of fun j => r ᵥ* P.c j) = r ᵥ* continuous_ad P.c ((P.Γ i)ᵀ j) := funext fun k => by
    simp only [vecMul, dotProduct, continuous_ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, Finset.mul_sum, mul_left_comm (r _)]
    exact Finset.sum_comm
  change (_ + _) ᵥ* P.c j = P.d i ∘ (r ᵥ* P.c j) + (r ᵥ* P.c j) ᵥ* P.Γ i + (P.Γ i)ᵀ j ᵥ* of fun j => r ᵥ* P.c j
  rw [a, b, add_vecMul, vecMul_vecMul, vecMul_vecMul, eq_add_of_sub_eq (ok.shiftDerivation i j), vecMul_add, vecMul_add]
  abel
theorem exists_encoding_of_length_le_three {n : ℕ} : ∀ w : List (Fin n), w.length ≤ 3 → ∃ u, ∀ b, dyadicScale (u, b) = w := fun
  | [], _ => ⟨![none, none, none], fun _ => rfl⟩
  | [i], _ => ⟨![some i, none, none], fun _ => rfl⟩
  | [i, j], _ => ⟨![some i, some j, none], fun _ => rfl⟩
  | [i, j, k], _ => ⟨![some i, some j, some k], fun _ => rfl⟩
variable {F : ℕ → ℕ} {T : AuxiliaryBounds} {m : T.termModel} {R n N : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem eval_bound_of_polynomial_rep (m0 : FrobeniusNorm m R) {f} (h : SubFamily m R f) (x) : firstRadius ℂ (A 1 R) (hCrossIntegral m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := h
  exact bounded_dependence_of_quotient m0.1 m0.2.1 (P := map (algebraMap AlgNumbers ℂ) P) (Q := C ((1 : ℤ) : ℂ)) ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun α => by
    rw [coeff_map]; exact K.P.height_bound_map _ (p.2 α)⟩ (boundedPoly_C (of_int_cast_abs_le (Int.ofNat_le.2 (K.P.eq_zero_of_zsmul_eq_zero m0.1 (k := 1))) (K.P.eq_zero_of_zsmul_eq_zero m0.1))) (by simp)
      (by rw [eval_C, Int.cast_one, mul_one, eval_map, comp_aeval_apply]; rfl)

theorem coordinateTail (g : MonotoneWithAckermannLowerBound F) (r1 : AlgRelTransitivity F) (en : M.BoundedIntegralProps F) (gatherAt : genericDerivativeBound F) (hRowTransition : boundedRowTransition F) (kl : realizedFrameIdentities) {D : Datum2} {o : TorsionExponents T D} {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {ψ}
    {a₀ a : complementDigitSum m n} {c₀ c : matrixSubring2.FiniteCoords μ n} {L : Subring T.F} {P : isChartPlace L N n} {𝓔 e e' f} {v v' : List (Fin n)}
    {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ms : HasBoundedModelData m R) (hIgnore : hasSplitHeight μ o m ψ) (gp : FrameworkConditions ξ ε)
    (h₀ : ∀ b, ψ (a₀.t b) = c₀.t b ∧ ∀ f, ψ (a₀.d b f) = c₀.δ b (ψ f)) (h : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f))
    (i₀ : a₀.Support2 ξ) (ia : a.Support2 ξ) (hN : N ≤ R) (ok : P.withinBounds) (hs : a₀.Has2 P) (re : Real c₀ P (ψ.comp L.subtype) 𝓔)
    (hw : ∀ i, List.length (w i) ≤ 2 ∧ P.jets (w i) (b i) = Pi.single i 1) (rj : firstRadius ℂ R (hCrossIntegral m ξ) (of fun (u : LatticeExpression n) k => ε (P.jets (dyadicScale u) u.2 k)))
    (l : v.length ≤ 3) (l' : v'.length ≤ 3) (hf : ψ f = blockMinGram c v e v' e') (valuation_condition_algebraic_iff : Corresponds R m a (fun _ => True) f) :
    Corresponds (F^[50] R) m a (SubFamily m (F^[50] R)) f := by
  obtain ⟨s, rfl, hBaseLe, a2, a1, hFifty⟩ : ∃ s : Sc, s.F = F ∧ (∀ k, R ≤ s.affineLineGrading k) ∧ (∀ x, A 2 x ≤ s.F x) ∧ A 1 R ≤ s.affineLineGrading 1 ∧ s.affineLineGrading 50 = F^[50] R :=
    ⟨scaleOfGrowthBound g ms.1.1, rfl, fun _ => (scaleOfGrowthBound g ms.1.1).up (i := 0), aLeM g (n := 1) (by omega), aLeM g (n := 1) (by omega) R, rfl⟩
  obtain ⟨d, d1, Φ, d2, -, d3, hD⟩ := valuation_condition_algebraic_iff
  obtain ⟨p, hp⟩ := exists_encoding_of_length_le_three v l
  obtain ⟨p', hp'⟩ := exists_encoding_of_length_le_three v' l'
  obtain ⟨η, he, hε⟩ := exists_fraction_field_evaluation gp
  obtain ⟨hKl, hKlBound⟩ := kl D K μ n c₀ N L P _ 𝓔 re
  have := levelPowerOperator.mk (ms.1.2.1.trans (hBaseLe 0))
  have := levelPowerOperator.mk (a.hn.trans_le (ms.1.2.2.2.1.trans (hBaseLe 0)))
  have := levelPowerOperator.mk (hN.trans (hBaseLe 0))
  have := levelPowerOperator.mk (d1.trans (hBaseLe 0))
  have en := fun k => en T m _ (frobenius_norm_mono ms.1 (hBaseLe k))
  let φ := ε.comp L.subtype
  have hAlgWord : ∀ w b, w.length ≤ 3 → ∀ k, firstRadius ℂ (s.affineLineGrading k) (hCrossIntegral m ξ) fun i => φ (P.jets w b i) := fun w b q k => by
    obtain ⟨u, q⟩ := exists_encoding_of_length_le_three w q
    rw [← q b]; exact algebraic_over_coords_mono2 (fun j => rj ((u, b), j)) (hBaseLe k)
  have hMapMem5 : ∀ i k, firstRadius ℂ (s.affineLineGrading k) (hCrossIntegral m ξ) ((P.Γ i).map φ) := fun i k => algebraic_over_coords_pi fun r => by
    have := hAlgWord (i :: w r) (b r) (Nat.succ_le_succ (hw r).1) k
    rwa [show P.jets (i :: w r) (b r) = P.Γ i r from Eq.trans (congrArg (fun x => P.d i ∘ x + x ᵥ* P.Γ i) (hw r).2) (funext fun j => by
      simp [Pi.single_apply, apply_ite (P.d i)])] at this
  have hAlgStep : ∀ k i (x : L), firstRadius ℂ (s.affineLineGrading k) (hCrossIntegral m ξ) (ε x) → firstRadius ℂ (s.affineLineGrading (k + 1)) (hCrossIntegral m ξ) (ε (P.d i x)) := fun k i x q => by
    rw [(hs i).2, s.succ_of_scale_by_q]; exact gatherAt T m _ (frobenius_norm_mono ms.1 (hBaseLe k)) ξ ε gp n a₀ i x i₀ q
  have tt : ∀ w b, firstRadius ℂ (s.affineLineGrading (2 * List.length w + 26)) (hCrossIntegral m ξ) ((of fun j => P.jets w b ᵥ* P.c j).map φ) := fun w b => by
    induction w with
    | nil =>
      convert value_bound_of_polynomial_map r1 (fun (q : (Fin n → Fin N → ℂ) × (Fin n → Fin N → ℂ)) => of fun j k => ∑ i, (q.1 i k * q.2 i j - q.1 i j * q.2 i k))
        (algebraic_over_coords_prod2 (algebraic_over_coords_pi fun i => hAlgWord [] i (by simp) 25) (algebraic_over_coords_pi fun i => hAlgWord [i] b (by simp) 25)) using 1
      exact Matrix.ext fun j k => (congrArg φ ((ψ.injective.comp Subtype.val_injective) (hKlBound b j k))).trans (by
        simp only [map_sum, map_sub, map_mul]; rfl)
    | cons i w ih =>
      rw [show P.jets (i :: w) b = P.d i ∘ P.jets w b + P.jets w b ᵥ* P.Γ i from rfl, hTagRight ok]
      generalize (of fun j => P.jets w b ᵥ* P.c j) = t at ih ⊢
      have u : firstRadius ℂ (s.affineLineGrading (2 * w.length + 26 + 1)) (hCrossIntegral m ξ) ((t.map (P.d i)).map φ) := fun p => hAlgStep _ i (t p.1 p.2.1) (fun _ => ih p) ()
      rw [Matrix.map_add _ (map_add φ), Matrix.map_add _ (map_add φ), Matrix.map_mul, Matrix.map_mul, transpose_map]
      have := value_bound_of_polynomial_map r1 (fun q : SquareMatrix N ℂ × SquareMatrix N ℂ × SquareMatrix N ℂ => q.1 + q.2.1 * q.2.2 + q.2.2ᵀ * q.2.1) (algebraic_over_coords_prod2 u (algebraic_over_coords_prod2 (algebraic_over_coords_mono2 ih s.up) (hMapMem5 i _)))
      dsimp only at this
      exact algebraic_over_coords_mono2 this (s.up (by rw [List.length_cons]; omega))
  have hAlgC : firstRadius ℂ (s.affineLineGrading 30) (hCrossIntegral m ξ) fun j => (P.c j).map φ := algebraic_over_coords_pi fun j => algebraic_over_coords_pi fun i => by
    have := algebraic_over_coords_mono2 (tt (w i) (b i)) (s.up (j := 30) (by have := (hw i).1; omega))
    simp only [(hw i).2, single_one_vecMul] at this
    exact fun k => this (j, k)
  obtain ⟨Y, hYInv, y2⟩ : ∃ Y : SquareMatrix N T.F, (of fun i j => ((P.c i * P.c j).trace : T.F)) * Y = 1 ∧ 𝓔 * (killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ = Y.map ψ := by
    have u := mul_nonsing_inv (of fun i j => ((P.c i * P.c j).trace : T.F)) (Ne.isUnit fun z => (isUnit_det_of_left_inverse hKl).ne_zero
      (((congrArg ψ z).symm.trans (ψ.map_det _)).symm.trans (map_zero ψ)))
    exact ⟨_, u, left_inv_eq_right_inv hKl ((map_mul ψ.mapMatrix _ _).symm.trans ((congrArg _ u).trans (map_one _)))⟩
  have hAlgY : firstRadius ℂ (s.affineLineGrading 33) (hCrossIntegral m ξ) (Y.map ε) := algebraic_over_coords_pi fun i => algebraic_over_coords_pi fun j => value_bound_right_inverse_entry r1 a2 (k := 31) (fun i j => by
    convert value_bound_of_polynomial_map r1 (fun q : Fin N → SquareMatrix N ℂ => (q i * q j).trace) hAlgC using 1
    exact (AddMonoidHom.map_trace φ _).trans (congrArg _ Matrix.map_mul)) ((map_mul ε.mapMatrix _ _).symm.trans ((congrArg _ hYInv).trans (map_one _))) i j
  have hMatOne : normProduct.ratMatrixToComplex (o.mat 1) = 1 := (congrArg _ (map_one _)).trans (map_one (Rat.castHom ℂ).mapMatrix)
  obtain ⟨κ, t1, -, t2⟩ := hRowTransition T m _ (frobenius_norm_mono ms.1 (hBaseLe 10)) ξ ε gp D o K μ ψ n a₀ a c₀ c 1 .refl hIgnore
    (fun b => ⟨(h₀ b).1, (h b).1, fun f => ⟨(h₀ b).2 f, (h b).2 f⟩⟩) (fun x => ⟨fun y => by rw [hMatOne, one_mulVec]; rfl, fun y _ => by
      rw [map_one, PureShimura2.L.realMatrix_one, one_mulVec]; exact ⟨Iff.rfl, fun _ => rfl⟩⟩)
    (fun j => by rw [inv_one, map_one]; exact s.succ_of_scale_by_q 9 ▸ (en 9 _).1 ξ gp.1 (value_bound_coordinate j)) i₀ ia
  obtain ⟨X, hX⟩ : ∃ X, X = of κ * of fun (u : LatticeExpression n) k => (P.jets (dyadicScale u) u.2 k : T.F) := ⟨_, rfl⟩
  have hRow : ∀ u, c.row (dyadicScale u) u.2 = (X.map ψ * 𝓔) u := fun u => by
    have := t2 u
    rw [hMatOne, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
    rw [hX, Matrix.map_mul, Matrix.mul_assoc]
    exact this.trans (funext fun k => (Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun u _ => congrArg _ (congrFun (realized_jet_row_eq re _ _) k).symm))
  have hFEq : f = (X * Y * Xᵀ) (p, e) (p', e') := ψ.injective (by
    rw [hf, blockMinGram, ← hp e, ← hp' e', hRow (p, e), hRow (p', e'), dotProduct_mulVec]
    refine congrFun₂ (show X.map ψ * 𝓔 * (killingMatrix2 D.L μ.M)⁻¹ * (X.map ψ * 𝓔)ᵀ = (X * Y * Xᵀ).map ψ from ?_) (p, e) (p', e')
    simp only [Matrix.map_mul, transpose_map, ← y2, transpose_mul, Matrix.mul_assoc])
  have hAlgF : firstRadius ℂ (s.affineLineGrading 34) (hCrossIntegral m ξ) (ε f) := by
    convert value_bound_of_polynomial_map r1 (fun q : Matrix (LatticeExpression n) (LatticeExpression n) ℂ × Matrix (LatticeExpression n) (Fin N) ℂ × SquareMatrix N ℂ => (q.1 * q.2.1 * q.2.2 * (q.1 * q.2.1)ᵀ) (p, e) (p', e'))
      (algebraic_over_coords_prod2 (u := (of κ).map ε) (algebraic_over_coords_mono2 t1 ((s.succ_of_scale_by_q 10).ge.trans s.up)) (algebraic_over_coords_prod2 (algebraic_over_coords_mono2 rj (hBaseLe 33)) hAlgY)) using 1
    refine (congrArg ε hFEq).trans (congrFun₂ (show (X * Y * Xᵀ).map ε = _ from ?_) _ _)
    simp only [hX, Matrix.map_mul, transpose_map]; rfl
  have hAlgEv : firstRadius ℂ (s.affineLineGrading 35) (hCrossIntegral m ξ) (T.ev ξ Φ) := by
    rw [← he, ← hD, map_mul η, map_pow η, he, hε, map_mul (T.ev ξ)]
    have := value_bound_of_polynomial_map r1 (fun q : ℂ × ℂ × ℂ => q.1 * (q.2.1 * q.2.2) ^ d) (algebraic_over_coords_prod2 hAlgF (algebraic_over_coords_prod2 (value_bound_coordinate (z := hCrossIntegral m ξ) (a.I 0))
      (algebraic_over_coords_mono2 (eval_bound_of_polynomial_rep ms.1 (ms.2 a.I) ξ) (a1.trans s.up))))
    exact this
  have := levelPowerOperator.mk (ms.1.2.2.2.1.trans (hBaseLe 0))
  have := levelPowerOperator.mk (ms.1.2.2.2.2.1.trans (hBaseLe 0))
  exact ⟨d, d1.trans ((hBaseLe 50).trans_eq hFifty), Φ, d2, (((en 36 Φ).2 (s.succ_of_scale_by_q 35 ▸ (en 35 Φ).1 ξ gp.1 hAlgEv)).2.2.1 _ (le_affineLineGrading_of_le s _ _) d3 d2).imp fun _ q =>
    ⟨permutation_expansion_mono q.1 ((s.succ_of_scale_by_q 36).ge.trans (s.up.trans_eq hFifty)), q.2⟩, d3, hD⟩

end PureShimuraBounds2.C.GenericValueBounds
