/- Reading edition
Encodes short derivative words, constructs compatible matrix equations and uses jet
reconstruction to recover all rows from an invertible selected submatrix.
-/

import P.SpecialPoints.D.DifferentialMatrixSystemsAndSpecialization

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.J
open Matrix PureShimura2 PureShimura2.matrixSubring2
open K (levelPowerOperator hcLe3 scaleOfGrowthBound le_affineLineGrading_of_le)
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
open normProduct (ratMatrixToComplex)
open M (hCrossIntegral FrobeniusNorm GeneralPosition2 SubFamily IsBoundedIntegral)
variable {F : ℕ → ℕ} (H : GenericDerivativeAndHeightInputs F) {T : AuxiliaryBounds} {D : Datum2} {o : TorsionExponents T D} {m : T.termModel} {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {ψ : T.F →+* μ.M} (hIgnore : hasSplitHeight μ o m ψ)
  {n N R : ℕ} {a : complementDigitSum m n} {c : matrixSubring2.FiniteCoords μ n} (hc : ∀ b, ψ (a.t b) = c.t b ∧ ∀ f, ψ (a.d b f) = c.δ b (ψ f)) {x ξ : T.X} {ε : T.F →+* ℂ}
  {g : T.G} {π : T.F →+* T.F} {π' : μ.M ≃ₐ[ℂ] μ.M} (pl : μ.IsPullback2 (o.mat g) π') (hLocalInput : ∀ f, ψ (π f) = π' (ψ f))
  {κ : LatticeExpression n → LatticeExpression n → T.F} {j : Matrix (LatticeExpression n) (Fin N) T.F} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} {I : LayeredIndex (LatticeExpression n) n N}
variable (I w b) in
def IsWordIndexing : Prop := (I.hxPolar = fun i u u' => dyadicScale u' = i :: dyadicScale u ∧ u'.2 = u.2) ∧ (I.z = fun b => (fun _ => none, b)) ∧
  ∀ k, dyadicScale (I.β k) = w k ∧ (I.β k).2 = b k
theorem exists_short_jet_indexing (h : ∀ i, (w i).length ≤ 2) (b : Fin N → Fin n) : ∃ I, IsWordIndexing w b I := by
  choose β h1 h2 using fun k => exists_encoding_of_length_le_three2 (w k) (Nat.le_succ_of_le (h k)) (b k)
  choose hLine2 h3 h4 using fun l k => exists_encoding_of_length_le_three2 (l :: w k) (Nat.succ_le_succ (h k)) (b k)
  exact ⟨⟨_, _, β, hLine2, fun l k => show dyadicScale (hLine2 l k) = l :: dyadicScale (β k) ∧ (hLine2 l k).2 = (β k).2 by rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩⟩,
    rfl, rfl, fun k => ⟨h1 k, h2 k⟩⟩
include hc hLocalInput in
theorem exists_aux_bound_of_ack_estimates {Γ e} : EncodedDifferentialSystem I (fun o => (j.map (applyOperator π a.d o)).map ψ) (ψ ∘ differentialCoefficients a.d κ (π ∘ a.t)) Γ e ↔
    EncodedDifferentialSystem I (fun o => (j.map ψ).map (applyOperator π'.toRingHom (fun i => (c.δ i).restrictScalars ℤ) o))
      (differentialCoefficients (fun i => (c.δ i).restrictScalars ℤ) ((of κ).map ψ) fun b => π' (c.t b)) Γ e := by
  refine iff_of_eq (congrArg₂ (EncodedDifferentialSystem I · · Γ e) (funext fun o => Matrix.ext fun u i => ?_) (funext fun i => ?_))
  · rcases o with (_ | _) | l
    exacts [rfl, hLocalInput _, (hc l).2 _]
  · rcases i with ⟨_ | l, u, v⟩ | ⟨p, l⟩
    exacts [rfl, (hc l).2 _, ((hc l).2 _).trans (congrArg (c.δ l) ((hLocalInput _).trans (congrArg π' (hc p).1)))]
include hc pl hLocalInput in
theorem exists_jet_system_of_row_transition (wi : IsWordIndexing w b I) {V : Matrix (Fin N) (Fin D.n) μ.M} {W : Matrix (Fin D.n) (Fin N) μ.M}
    (monomialProduct : j.map ψ * V = of fun u => c.row (dyadicScale u) u.2) (hMemIff14 : V * W = 1) (hκ : ∀ u, (π' ∘ c.row (dyadicScale u) u.2) ᵥ*
      (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (dyadicScale v) v.2) :
    ∃ Γ e, EncodedDifferentialSystem I (fun o => (j.map (applyOperator π a.d o)).map ψ) (ψ ∘ differentialCoefficients a.d κ (π ∘ a.t)) Γ e := by
  have k : ∀ u, (π' ∘ c.row (dyadicScale u) u.2) ᵥ* (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M) =
      ((of κ).map ψ * of fun u : LatticeExpression n => c.row (dyadicScale u) u.2) u := fun u =>
    (hκ u).trans (vecMul_eq_sum ((of κ).map ψ u) (of fun u : LatticeExpression n => c.row (dyadicScale u) u.2)).symm
  have hEqSymm := fun u => (k u).symm.trans (P.pull_row_eq c (P.isUnit_det_group_matrix g) pl (dyadicScale u) u.2).symm
  simp only [exists_aux_bound_of_ack_estimates hc hLocalInput]
  refine exists_solution_of_split_factorization (g := (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M)) monomialProduct hMemIff14 (fun i u u' h => ?_) (funext k) (fun p => ?_) fun i r => ?_
  · rw [wi.1] at h
    change c.δ i ∘ c.row (dyadicScale u) u.2 = c.row (dyadicScale u') u'.2
    rw [h.1, h.2]
    rfl
  · rw [hEqSymm, wi.2.1]
    exact P.row_nil_change (c := c) (c' := P.pull c (P.isUnit_det_group_matrix g) pl) p
  · refine (congrArg (c.δ i ∘ ·) (hEqSymm (I.β r))).trans ((P.derivation_row_change_of_coords (c := P.pull c (P.isUnit_det_group_matrix g) pl) (c' := c) i _).trans
      (Finset.sum_congr rfl fun l _ => ?_))
    have h := I.h l r
    rw [wi.1] at h
    rw [hEqSymm, h.1, h.2]
    rfl
include hIgnore hc pl hLocalInput in
theorem exists_inverse_and_row_expansion (jet_row_reconstruction_of_inputs : jetRowReconstruction) (wi : IsWordIndexing w b I) (iso : D.EquivariantBasisChanges D (o.mat g)) (hProd5 : FormAlgebra D (o.mat g) (o.pr x)) (hFlatRep : c.weightedSimplex (o.pr x)) (hx : a.Support2 x)
    (hValProp2 : ∀ f z, Val m.Γ x f z → fixedByLevelThree (ψ f)) (hKappaVal : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) {v : Matrix (LatticeExpression n) (Fin N) ℂ}
    (hWitness : ∀ u i, Val m.Γ x (j u i) (v u i)) (intCast_mulVec_eq : GateVarIndex I v) (q : Qq I (fun o => (j.map (applyOperator π a.d o)).map ε, ε ∘ differentialCoefficients a.d κ (π ∘ a.t))) :
    ∃ Z : SquareMatrix N T.F, Z * j.submatrix I.β id = 1 ∧ ((j * Z).map ψ * of fun i => c.row (w i) (b i)) = of fun u => c.row (dyadicScale u) u.2 := by
  have hValPi : ∀ f z, Val ⊥ x f z → Val ⊥ x (π f) z := fun f z h => by
    rw [hIgnore.val] at h ⊢
    have k := (pl (ψ f)).2 _ hFlatRep.1
    rw [hProd5.1] at k
    rw [hLocalInput]
    exact ⟨k.1.2 h.1, (k.2 (k.1.2 h.1)).trans h.2⟩
  have hValD : ∀ i f, (∃ z, Val ⊥ x f z) → ∃ z, Val ⊥ x (a.d i f) z := fun i f ⟨z, h⟩ =>
    ⟨_, (hIgnore.val _ _ _).2 ⟨(hc i).2 f ▸ (hFlatRep.2 i).2 _ ((hIgnore.val _ _ _).1 h).1, rfl⟩⟩
  choose coordWeight hd using fun i u k => derivation_preserves_regular m a x hx i _ _ (hWitness u k)
  choose k' hk using show ∀ i, ∃ z, Val ⊥ x (differentialCoefficients a.d κ (π ∘ a.t) i) z by
    rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
    exacts [hKappaVal u v, hValD l _ (hKappaVal u v), hValD l _ ⟨_, hValPi _ _ (P.val_bot4 (val_chart_coordinate_ratio a hx p))⟩]
  obtain ⟨-, Γ, e, Z, E, z⟩ := dual_apply_sum_mul_eval (I := I) ε (w := fun o => j.map (applyOperator π a.d o)) (w' := Sum.elim (fun _ => v) fun i => of (coordWeight i)) (by
    rintro ((_ | _) | l) u i
    exacts [P.val_bot4 (hWitness u i), hValPi _ _ (P.val_bot4 (hWitness u i)), P.val_bot4 (hd l u i)]) hk (fun _ => intCast_mulVec_eq.1) q
  have E' := (exists_aux_bound_of_ack_estimates hc hLocalInput).1 (E.map ψ)
  have hPsiMem : ∀ f : regularSubring T ⊥ x, ψ f ∈ μ.O (o.pr x) := fun f => ((hIgnore.val _ _ _).1 (val_residueMap f)).1
  have z' : (Z.map (↑)).map ψ * (j.map ψ).submatrix I.β id = 1 :=
    (Matrix.map_mul (f := ψ)).symm.trans ((congrArg (·.map ψ) z).trans (Matrix.map_one _ ψ.map_zero ψ.map_one))
  let Q : isChartPlace μ.M N n := ⟨c.t, fun i => (c.δ i).restrictScalars ℤ, 0, 0, fun i => ((Γ i).map (↑)).map ψ, (j.map ψ).submatrix I.z id, 0⟩
  have hLift := towerCombinationSystem Q (j := j.map ψ) (fun p => congrArg (j.map ψ) (congrFun wi.2.1 p)) fun i u u' h => E'.1 i u u' (wi.1 ▸ h)
  have hOfEq : (of fun i => Q.jets (w i) (b i)) = (j.map ψ).submatrix I.β id :=
    funext fun i => (congrArg₂ Q.jets (wi.2.2 i).1 (wi.2.2 i).2).symm.trans (hLift _)
  obtain ⟨X, hX⟩ := intCast_mulVec_eq.2
  refine ⟨Z.map (↑), z, funext fun u => ?_⟩
  have U := jet_row_reconstruction_of_inputs D K μ n c N _ π' _ Q ((e.map (↑)).map ψ) ((Z.map (↑)).map ψ) w b iso hProd5 pl hFlatRep
    (fun i => ⟨rfl, (hc i).1 ▸ hValProp2 _ _ (val_chart_coordinate_ratio a hx i), fun _ => rfl⟩)
    (fun i p => ⟨⟨((hIgnore.val _ _ _).1 (P.val_bot4 (hWitness _ _))).1, hValProp2 _ _ (hWitness _ _)⟩, fun k => ⟨hPsiMem _, fun γ h σ s => ?_, hPsiMem _, hPsiMem _,
      fun γ h σ s => ?_⟩⟩)
    (by rw [hOfEq]; exact z')
    (P.rank_eq_of_right_inverse ((congrArg (· * X) (Matrix.ext fun p k => ((hIgnore.val _ _ _).1 (P.val_bot4 (hWitness (I.z p) k))).2)).trans hX))
    (flat E' z' fun i f => (P.derivation_expand_in_frame (P.pull c (P.isUnit_det_group_matrix g) pl) c i _).trans
      (Finset.sum_congr rfl fun l _ => congrArg _ (P.conjDerivation_apply2 _ _)))
    ((congrArg (submatrix · I.z id) E'.2.1).trans E'.2.2.1) (dyadicScale u) u.2
  · rw [hLift] at U
    rw [Matrix.map_mul]
    exact U.symm
  · refine congrFun₂ (map_eq_self_of_fixed_left_product σ.toRingHom z' (Matrix.ext fun _ _ => hValProp2 _ _ (hWitness _ _) γ h σ s) ?_) p k
    rw [show (j.map ψ).submatrix I.β id * Q.Γ i = _ from (E.map ψ).indicatorWeight i]
    exact Matrix.ext fun _ _ => (map_sub σ _ _).trans (congrArg₂ _ (hValProp2 _ _ (hWitness _ _) γ h σ s) (hValProp2 _ _ (hd _ _ _) γ h σ s))
  · refine congrFun₂ (map_eq_self_of_fixed_left_product σ.toRingHom z' (Matrix.ext fun _ _ => hValProp2 _ _ (hWitness _ _) γ h σ s) ?_) p k
    rw [mul_eq_one_comm.1 z']
    exact Matrix.map_one _ (map_zero _) (map_one _)

include H hIgnore hc pl hLocalInput in
theorem small (jet_row_reconstruction_of_inputs : jetRowReconstruction) (h0 : FrobeniusNorm m R) (hNLeR2 : N ≤ R) (gp : FrameworkConditions ξ ε) (iso : D.EquivariantBasisChanges D (o.mat g)) (hProd5 : FormAlgebra D (o.mat g) (o.pr x))
    (hFlatRep : c.weightedSimplex (o.pr x)) (hx : a.Support2 x) (hValProp2 : ∀ f z, Val m.Γ x f z → fixedByLevelThree (ψ f)) (pb : encodedChartWitness g π)
    (hValTransfer2 : ∀ x a c, Val ⊥ x (π a) c ↔ Val ⊥ (g • x) a c) {p : (m.κ → ℂ) → ℂ} (hp : ArithmeticCompatibleForms ℂ R p) (hEvalEq52 : ∀ x, T.ev x (m.J a.I) = p (hCrossIntegral m x))
    (hStab2 : hasBoundedCoords ℂ R (hCrossIntegral m x)) (r1 : firstRadius ℂ R (hCrossIntegral m ξ) (hCrossIntegral m ξ)) (r2 : firstRadius ℂ R (hCrossIntegral m ξ) (hCrossIntegral m (g • ξ)))
    {Q : isChartPlace (regularSubring T m.Γ x) N n} (ok : Q.withinBounds) (re : matrixSubring2.Real c Q (ψ.comp (regularSubring T m.Γ x).subtype) (of fun i => c.row (w i) (b i)))
    (hw : ∀ i, (w i).length ≤ 2 ∧ Q.jets (w i) (b i) = Pi.single i 1) {Y : SquareMatrix N (regularSubring T m.Γ x)}
    (kl : (of fun i => c.row (w i) (b i)) * (killingMatrix2 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ *
      Y.map (ψ.comp (regularSubring T m.Γ x).subtype) = 1)
    (hj : ∀ u k, ψ (j u k) = blockMinGram c (dyadicScale u) u.2 (w k) (b k) ∧ Corresponds R m a (fun _ => True) (j u k))
    (hKappaAlg : firstRadius ℂ R (hCrossIntegral m ξ) fun u v => ε (κ u v)) (hKappaVal : ∀ u v, ∃ z, Val ⊥ x (κ u v) z) (hκ : ∀ u, (π' ∘ c.row (dyadicScale u) u.2) ᵥ*
      (ratMatrixToComplex (o.mat g)).map (algebraMap ℂ μ.M) = ∑ v, ψ (κ u v) • c.row (dyadicScale v) v.2) :
    firstRadius ℂ ((scaleOfGrowthBound H.g h0.1).affineLineGrading 28) (hCrossIntegral m ξ) (of fun (u : LatticeExpression n) k => ε (Q.jets (dyadicScale u) u.2 k)) := by
  obtain ⟨I, wi⟩ := exists_short_jet_indexing (fun i => (hw i).1) b
  have u0 := fun i => (scaleOfGrowthBound H.g h0.1).up (Nat.zero_le i)
  have := fun i => H.adjugateTracePairing.hcLe3 ((scaleOfGrowthBound H.g h0.1).exists_model_with_given_periods i)
  have := level_power_operator_of_le H h0.1 h0.2.1
  have := level_power_operator_of_le H h0.1 (a.hn.trans_le h0.2.2.2.1)
  have := level_power_operator_of_le H h0.1 hNLeR2
  have hCardBound := fun i => quintic_arith_bound H h0.1 (Fintype.card (LatticeExpression n)) i
  have hSupported : a.Support2 ξ := one_smul T.G ξ ▸ supported_on_smul a gp.1 hx 1
  obtain ⟨r, hr⟩ : ∃ r, r = of fun u : LatticeExpression n => Q.jets (dyadicScale u) u.2 := ⟨_, rfl⟩
  have e1 : r.map (ψ.comp (regularSubring T m.Γ x).subtype) * (of fun i => c.row (w i) (b i)) = of fun u => c.row (dyadicScale u) u.2 :=
    hr ▸ funext fun u => P.realized_jet_row_eq re _ _
  have e2 : j.map ψ = (of fun u : LatticeExpression n => c.row (dyadicScale u) u.2) * ((killingMatrix2 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (b i))ᵀ) :=
    Matrix.ext fun u k => (hj u k).1
  have tr := fun V W => exists_jet_system_of_row_transition (j := j) (V := V) (W := W) (κ := κ) hc pl hLocalInput wi
  have hVal := fun j v => exists_inverse_and_row_expansion (j := j) (v := v) (ε := ε) hIgnore hc pl hLocalInput jet_row_reconstruction_of_inputs wi iso hProd5 hFlatRep hx hValProp2 hKappaVal
  generalize (of fun i => c.row (w i) (b i)) = 𝓔 at *
  have hMapMul : j.map ψ * Y.map (ψ.comp (regularSubring T m.Γ x).subtype) = r.map (ψ.comp (regularSubring T m.Γ x).subtype) := by
    rw [e2, ← e1, Matrix.mul_assoc _ 𝓔, Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, kl, Matrix.mul_one]
  have hMul : j * Y.map (↑) = r.map (↑) := Matrix.map_injective ψ.injective ((Matrix.map_mul (f := ψ)).trans hMapMul)
  replace tr := tr (Y.map (ψ.comp (regularSubring T m.Γ x).subtype) * 𝓔) ((killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ) (by rw [← Matrix.mul_assoc, hMapMul, e1])
    (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc 𝓔, mul_eq_one_comm.1 kl]) hκ
  have hC : ∀ v : Matrix (LatticeExpression n) (Fin N) ℂ, (∀ u i, Val ⊥ x (j u i) (v u i)) → GateVarIndex I v := fun v hWitness => by
    have := (residueMap11 T m.Γ x).charZero
    obtain ⟨X, hX⟩ := exists_right_inverse ok
    have e : v * Y.map (residueMap11 T m.Γ x) = r.map (residueMap11 T m.Γ x) := Matrix.ext fun u k => val_unique
      (val_sum12 _ fun i => val_mul53 (hWitness u i) (P.val_bot4 (val_residueMap (Y i k))))
      ((congrArg (Val ⊥ x · _) (congrFun₂ hMul u k)).mpr (P.val_bot4 (val_residueMap (r u k))))
    have one := Matrix.map_one (n := Fin N) _ (residueMap11 T m.Γ x).map_zero (residueMap11 T m.Γ x).map_one
    have rβ : r.submatrix I.β id = 1 := funext fun k => by
      rw [hr]
      change Q.jets (dyadicScale (I.β k)) (I.β k).2 = _
      rw [(wi.2.2 k).1, (wi.2.2 k).2, (hw k).2]
      exact funext fun l => (Pi.single_apply k 1 l).trans (if_congr eq_comm rfl rfl)
    have hSubmatrix : r.submatrix I.z id = Q.l := by rw [hr, wi.2.1]; rfl
    refine ⟨(isUnit_det_of_right_inverse ((congrArg (submatrix · I.β id) e).trans
      ((congrArg (·.map (residueMap11 T m.Γ x)) rβ).trans one))).ne_zero, Y.map (residueMap11 T m.Γ x) * X.map (residueMap11 T m.Γ x), ?_⟩
    rw [← Matrix.mul_assoc, show v.submatrix I.z id * Y.map (residueMap11 T m.Γ x) = Q.l.map (residueMap11 T m.Γ x) from (congrArg (submatrix · I.z id) e).trans
      (congrArg (·.map (residueMap11 T m.Γ x)) hSubmatrix), ← Matrix.map_mul, hX]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hR2 := valClosure H h0.1 0 (graph_bound_coordinate_ratios _ (fun b : Fin n => a.I (b.cast a.hn).succ) (a.I 0)) (coordinate_count_fun_le h0.2.1) r2
  rw [← funext fun b => val_unique (gp.2 _) ((hValTransfer2 _ _ _).2 (P.val_bot4 (val_chart_coordinate_ratio a (supported_on_smul a gp.1 hx g) b)))] at hR2
  have gatherAt := fun i => H.gatherAt T m _ (frobenius_norm_mono h0 (u0 i)) ξ ε gp n a
  obtain ⟨j', ⟨v, hWitness, intCast_mulVec_eq⟩, q, rj⟩ := spec H a (frobenius_norm_mono h0 (u0 6)) gp hx pb hValTransfer2 (fun j => (hp j).imp fun _ h => ⟨AlgebraicHeight.permutation_expansion_mono h.1 (u0 _), h.2⟩)
    hEvalEq52 (fun j => AlgebraicHeight.alg_bound_mono (hStab2 j) (u0 _)) (algebraic_over_coords_mono r1 (u0 _)) (algebraic_over_coords_mono r2 (u0 _)) (hCardBound 5).le ((Fintype.card_fin N).trans_le (hNLeR2.trans (u0 _)))
    (quintic_arith_bound H h0.1 (Fintype.card (PreservesUpper (LatticeExpression n) n)) 5).le (fun u k => (hj u k).2.imp fun _ h => ⟨h.1.trans (u0 _), h.2⟩)
    (k := differentialCoefficients a.d κ (π ∘ a.t)) (algebraic_over_coords_pi.2 (by
      rintro (⟨_ | l, u, v⟩ | ⟨p, l⟩)
      exacts [algebraic_over_coords_mono (algebraic_over_coords_pi.1 (algebraic_over_coords_pi.1 hKappaAlg u) v) (u0 _), algebraic_over_coords_mono (gatherAt 5 l _ hSupported (algebraic_over_coords_mono (algebraic_over_coords_pi.1 (algebraic_over_coords_pi.1 hKappaAlg u) v) (u0 _)))
        ((scaleOfGrowthBound H.g h0.1).succ_of_scale_by_q 5).ge, algebraic_over_coords_mono (gatherAt 5 l _ hSupported (algebraic_over_coords_pi.1 hR2 p)) ((scaleOfGrowthBound H.g h0.1).succ_of_scale_by_q 5).ge]))
    (PureShimuraBounds2.K.P.predicate_bound_mono (rank_conditions_invariant (hcLe3 ((scaleOfGrowthBound H.g h0.1).exists_model_with_given_periods (1 + 1))) I) (growth_bound_le_scale_add_four H h0.1 2 30))
    (PureShimuraBounds2.K.P.predicate_bound_mono (system_solvability_invariant (hcLe3 ((scaleOfGrowthBound H.g h0.1).exists_model_with_given_periods (1 + 1))) I) (growth_bound_le_scale_add_four H h0.1 2 36)) hC
    fun x' w' k' h1 h2 d => (dual_apply_sum_mul_eval ψ (w := fun o => j.map (applyOperator π a.d o)) h1 h2 d fun _ => tr).1
  obtain ⟨Z, z, hZSpec⟩ := hVal j' v hWitness intCast_mulVec_eq q
  have hJZ : j' * Z = r.map (↑) := Matrix.map_injective ψ.injective (by
    have := congrArg (· * (killingMatrix2 D.L μ.M)⁻¹ * 𝓔ᵀ * Y.map (ψ.comp (regularSubring T m.Γ x).subtype)) (hZSpec.trans e1.symm)
    simp only [Matrix.mul_assoc] at this kl
    rwa [kl, Matrix.mul_one, Matrix.mul_one] at this)
  have := valClosure H h0.1 (22 + 1) (graph_bound_normalized_matrix _ I) (coordinate_count_fun_le h0.2.1) (algebraic_over_coords_mono rj (Function.iterate_add_apply F 17 6 R).ge)
  rw [inv_eq_left_inv (A := (j'.map ε).submatrix I.β id) (B := Z.map ε) ((Matrix.map_mul (f := ε)).symm.trans
    ((congrArg (·.map ε) z).trans (Matrix.map_one _ ε.map_zero ε.map_one))), ← Matrix.map_mul, hJZ, hr] at this
  exact this
end PureShimuraBounds2.C.J
