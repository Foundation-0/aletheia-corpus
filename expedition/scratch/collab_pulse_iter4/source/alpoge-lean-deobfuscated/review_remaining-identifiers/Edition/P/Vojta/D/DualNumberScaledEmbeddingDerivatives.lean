/- Reading edition
Computes polynomial evaluations over rational dual numbers using partial derivatives and
identifies scaled embedding derivatives with the prescribed matrix entries divided by
coordinates.
-/

module
public import P.Vojta.R.RationalTangentAndSpanningConditions
public import P.Vojta.L.LiftedRegularSystems
public import P.Vojta.G.GenericRootSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.FourPointHypotheses
open MvPolynomial NumberField StatementData ArithmeticCore.V.Vojta
open ArithmeticCore.V.Main7.SubstMap (subst)
open TrivSqZeroExt

namespace ScaledEmbeddingTangentIdentity

theorem fst_eval_int {κ : Type} (y : κ → TrivSqZeroExt ℚ ℚ) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).fst = eval₂ (Int.castRingHom ℚ) (fun k => (y k).fst) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C, eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

theorem snd_eval_int_eq_sum_pderiv {κ : Type} [Fintype κ] (y : κ → TrivSqZeroExt ℚ ℚ) (p : MvPolynomial κ ℤ) :
    (eval₂ (Int.castRingHom _) y p).snd =
      ∑ k, (y k).snd * eval₂ (Int.castRingHom ℚ) (fun k => (y k).fst) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    simp only [eval₂_mul, eval₂_X, snd_mul, smul_eq_mul, op_smul_eq_mul, hp, fst_eval_int, pderiv_mul,
      pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp only [eval₂_add, eval₂_mul, eval₂_X, apply_ite (eval₂ _ _), eval₂_zero, mul_add, mul_ite, mul_zero,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_mul]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring

theorem fst_eval_coeff_poly {γ ι : Type} (c : γ → TrivSqZeroExt ℚ ℚ) (t : ι → TrivSqZeroExt ℚ ℚ) (θ : TrivSqZeroExt ℚ ℚ)
    (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalCoeffPoly c t θ P).fst = evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst P :=
  GenericSpecialization.map_evalCoeffPoly5 (fstHom ℚ ℚ ℚ).toRingHom c t θ P

theorem coeff_pderiv_add {κ : Type} (k : κ) (p q : Polynomial (MvPolynomial κ ℤ)) :
    ((p + q).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      (p.sum fun n b => Polynomial.monomial n (pderiv k b)) + q.sum fun n b => Polynomial.monomial n (pderiv k b) :=
  Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by simp)

theorem coeff_pderiv_monomial {κ : Type} (k : κ) (n : ℕ) (a : MvPolynomial κ ℤ) :
    ((Polynomial.monomial n a).sum fun n b => Polynomial.monomial n (pderiv k b)) =
      Polynomial.monomial n (pderiv k a) :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem snd_eval_coeff_poly {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → TrivSqZeroExt ℚ ℚ) (t : ι → TrivSqZeroExt ℚ ℚ)
    (θ : TrivSqZeroExt ℚ ℚ) (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    (evalCoeffPoly c t θ P).snd = ∑ k, (Sum.elim c t k).snd * evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst
      (P.sum fun n b => Polynomial.monomial n (pderiv k b)) +
      evalCoeffPoly (fun k => (c k).fst) (fun k => (t k).fst) θ.fst (Polynomial.derivative P) * θ.snd := by
  have hfst : (fun k => (Sum.elim c t k).fst) = Sum.elim (fun k => (c k).fst) (fun k => (t k).fst) := by
    funext k; cases k <;> rfl
  have hA : ∀ a, (evaluationHom2 c t a).fst = evaluationHom2 (fun k => (c k).fst) (fun k => (t k).fst) a := fun a => by
    rw [evaluationHom2, coe_eval₂Hom, fst_eval_int, hfst]; rfl
  have hB : ∀ a, (evaluationHom2 c t a).snd =
      ∑ k, (Sum.elim c t k).snd * evaluationHom2 (fun k => (c k).fst) (fun k => (t k).fst) (pderiv k a) := fun a => by
    rw [evaluationHom2, coe_eval₂Hom, snd_eval_int_eq_sum_pderiv, hfst]; rfl
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [evalCoeffPoly, coeff_pderiv_add, Polynomial.eval₂_add, snd_add, Polynomial.derivative_add] at *
    rw [hp, hq]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n a =>
    simp only [evalCoeffPoly, coeff_pderiv_monomial, Polynomial.eval₂_monomial, snd_mul, fst_pow, snd_pow, smul_eq_mul, op_smul_eq_mul, hA, hB,
      Polynomial.derivative_monomial, map_mul, map_natCast, nsmul_eq_mul, Finset.sum_mul, Nat.pred_eq_sub_one]
    simp only [mul_assoc]
    ring

theorem snd_eval_params_vars_eq_sum_pderiv {γ ι : Type} [Fintype γ] [Fintype ι] (c : γ → ℚ) (x u : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evaluationHom2 (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) (fun m => inl (x m) + inr (u m)) P).snd =
      ∑ m, u m * aeval x (pderiv m (subst c P)) := by
  have h : (fun k => (Sum.elim (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) (fun m => inl (x m) + inr (u m)) k).fst) =
      Sum.elim c x := by
    funext k; cases k <;> simp [algebraMap_eq_inl]
  rw [evaluationHom2, coe_eval₂Hom, snd_eval_int_eq_sum_pderiv, h, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, algebraMap_eq_inl, snd_inl, zero_mul,
    Finset.sum_const_zero, zero_add, snd_add, snd_inr]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← GenericSpecialization.subst_pderiv_inr, ← GenericSpecialization.eval_params_vars_eq_aeval_subst2]
  simp [evaluationHom2]

theorem aeval_pderiv_subst {γ ι : Type} (c : γ → ℚ) (y : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) (m : ι) :
    aeval y (pderiv m (subst c P)) = evaluationHom2 c y (pderiv (.inr m) P) := by
  rw [← GenericSpecialization.subst_pderiv_inr, ← GenericSpecialization.eval_params_vars_eq_aeval_subst2]
  rfl

end ScaledEmbeddingTangentIdentity

namespace RationalTangentConditions
open ScaledEmbeddingTangentIdentity

theorem log_deriv_eq_matrix_div_coord : ScaledEmbeddingTangentIdentity := by
  intro σ _ _ r 𝓛 x V A γ _ 𝒮 c j ϑ hcj hJAux hreg hWAux hyp i l
  classical
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i))
  set z : γ ⊕ Fin 𝓛.s → ℚ := Sum.elim 0 (Pi.single i 1)
  obtain ⟨hW2, hW', hANonzero⟩ := hreg
  set δ := -(∑ k, z k * evalCoeffPoly c t ϑ (𝒮.W.sum fun n b => Polynomial.monomial n (pderiv k b))) /
    evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W)
  set theta : Fin 𝓛.s → TrivSqZeroExt ℚ ℚ := fun k => inl (t k) + inr (Pi.single i 1 k)
  set θ : TrivSqZeroExt ℚ ℚ := inl ϑ + inr δ
  have e1 : (fun k => ((algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) k).fst) = c := by
    funext k; simp [algebraMap_eq_inl]
  have e2 : (fun k => (theta k).fst) = t := by funext k; simp [theta]
  have hThetaFst : θ.fst = ϑ := by simp [θ]
  have hfst : ∀ P, (evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ P).fst = evalCoeffPoly c t ϑ P := fun P => by
    rw [fst_eval_coeff_poly, e1, e2, hThetaFst]
  have hsnd : ∀ P, (evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ P).snd = 𝒮.residueRatio c t ϑ z P := fun P => by
    have hSndEq : ∀ k, (Sum.elim (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ c) theta k).snd = z k := by
      rintro (k | k)
      · simp [algebraMap_eq_inl, z]
      · simp only [Sum.elim_inr, theta, z, snd_add, snd_inl, snd_inr, zero_add]
    rw [snd_eval_coeff_poly, e1, e2, hThetaFst]
    simp only [hSndEq, ScaledEmbedding.residueRatio, θ, snd_add, snd_inl, snd_inr, zero_add, δ]
    ring
  have hB0 : evalCoeffPoly c t ϑ 𝒮.B ≠ 0 := fun h => hANonzero l (by simp [ScaledEmbedding.coord2, h])
  have hEvalANe : evalCoeffPoly c t ϑ (𝒮.A l) ≠ 0 := fun h => hANonzero l (by simp [ScaledEmbedding.coord2, h])
  have hW : evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ 𝒮.W = 0 := by
    refine TrivSqZeroExt.ext ?_ ?_
    · rw [hfst]; exact hW2
    · rw [hsnd]; simp only [ScaledEmbedding.residueRatio, snd_zero]; field_simp; ring
  have hBUnit : IsUnit (evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ 𝒮.B) :=
    isUnit_iff_isUnit_fst.2 (by rw [hfst]; exact hB0.isUnit)
  obtain ⟨hHypFst, hHypSnd⟩ := hyp _ theta θ hW hBUnit
  set Y : σ ⊕ Fin r → TrivSqZeroExt ℚ ℚ := fun m => evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ (𝒮.A m) *
    Ring.inverse (evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ 𝒮.B)
  have hYMul : ∀ m, Y m * evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ 𝒮.B = evalCoeffPoly (algebraMap ℚ _ ∘ c) theta θ (𝒮.A m) :=
    fun m => Ring.inverse_mul_cancel_right _ _ hBUnit
  have hYFst : ∀ m, (Y m).fst = x m := fun m => by
    have h := congrArg TrivSqZeroExt.fst (hYMul m)
    rw [fst_mul, hfst, hfst] at h
    rw [eq_div_of_mul_eq hB0 h, ← hWAux]
    rfl
  set u : σ ⊕ Fin r → ℚ := fun m => (Y m).snd
  have hLinEq : ∀ m, x m * 𝒮.residueRatio c t ϑ z 𝒮.B + u m * evalCoeffPoly c t ϑ 𝒮.B = 𝒮.residueRatio c t ϑ z (𝒮.A m) := fun m => by
    have h := congrArg TrivSqZeroExt.snd (hYMul m)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hfst, hsnd, hsnd, hYFst] at h
    exact h
  have hYEq : Y = fun m => inl (x m) + inr (u m) :=
    funext fun m => TrivSqZeroExt.ext (by simp [hYFst]) (by simp [u])
  have hUOrth : ∀ i' ∉ Finset.univ.map (leftIndexEmbedding 𝓛), ∑ m, u m * aeval x (pderiv m (subst 𝓛.c (jacobianMatrix 𝓛 i'))) = 0 := by
    intro i' hi'
    have h := (hHypFst i').resolve_right fun ⟨a, ha⟩ => hi' (ha ▸ Finset.mem_map_of_mem _ (Finset.mem_univ a))
    change evaluationHom2 _ Y _ = 0 at h
    rw [hYEq] at h
    have h2 : evaluationHom2 (algebraMap ℚ (TrivSqZeroExt ℚ ℚ) ∘ 𝓛.c) (fun m => inl (x m) + inr (u m)) (jacobianMatrix 𝓛 i') = 0 := by
      rw [← h]
      simp only [evaluationHom2, coe_eval₂Hom, eval₂_rename, Sum.elim_comp_map, ← hcj]
      rfl
    rw [← snd_eval_params_vars_eq_sum_pderiv, h2, snd_zero]
  have hAOrth : ∀ i' ∉ Finset.univ.map (leftIndexEmbedding 𝓛), ∑ m, A i m * aeval x (pderiv m (subst 𝓛.c (jacobianMatrix 𝓛 i'))) = 0 := by
    rintro (a | k) hi'
    · have ha : a ∉ Finset.univ.map 𝓛.e := fun h => hi' (by simpa [leftIndexEmbedding] using h)
      rw [show jacobianMatrix 𝓛 (.inl a) = rename (Sum.map id Sum.inl) (𝓛.R a) from rfl,
        LiftedRegularity.subst_rename_sum_map, Fintype.sum_sum_type]
      have h0 : ∀ k, pderiv (Sum.inr k) (rename Sum.inl (subst 𝓛.c (𝓛.R a)) : MvPolynomial (σ ⊕ Fin r) ℚ) = 0 :=
        fun k => pderiv_eq_zero_of_notMem_vars fun hk => by
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (vars_rename _ _ hk)
          exact Sum.inl_ne_inr hb
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, add_zero, pderiv_rename Sum.inl_injective,
        aeval_rename, aeval_pderiv_subst]
      rw [← (hJAux.hSolutions2 i).2 a ha]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    · simp only [show jacobianMatrix 𝓛 (.inr k) = 𝓛.ρ k from rfl, aeval_pderiv_subst]
      rw [← (hJAux.hSolutions2 i).1 k]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hE := (LiftedRegularity.substituted_equations_of_approx σ r 𝓛 x V A hJAux).2 (u - A i) (fun m hm => by
      obtain ⟨i', -, rfl⟩ := Finset.mem_map.1 hm
      have h := hHypSnd i'
      change Y _ = theta i' at h
      simp only [Pi.sub_apply, u, h, theta, snd_add, snd_inl, snd_inr, zero_add]
      simp [leftIndexEmbedding, hJAux.A_inl, Pi.single_apply, eq_comm])
    (fun i' hi' => by simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hUOrth i' hi', hAOrth i' hi', sub_zero])
  have hul : u l = A i l := sub_eq_zero.1 (congrFun hE l)
  have hxl : x l = evalCoeffPoly c t ϑ (𝒮.A l) / evalCoeffPoly c t ϑ 𝒮.B := by rw [← hWAux]; rfl
  have h2 := hLinEq l
  rw [← hul, hxl] at *
  simp only [ScaledEmbedding.logDeriv4]
  field_simp at h2 ⊢
  linear_combination -h2

end RationalTangentConditions
end ArithmeticCore.V.FourPointHypotheses
